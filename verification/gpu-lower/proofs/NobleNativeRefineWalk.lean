import NobleNativeRefinePath

/-!
Soundness of `NobleNativeRefine.validate`: an image the validator accepts
returns the value its NSSA source computes, for every valid call whose
source run keeps its heap accesses inside the native regions.

`walk_sound` and `loop_sound` follow the walk: each source step keeps the
path invariant `Cons`, each sync point yields a native path to the next
location relation `Sim`, and a loop runs its body path once per iteration.
-/
set_option autoImplicit false
namespace NobleByteLev.Native.Refine
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev.Native.Sym
open NobleBoundedBreakSem (SWBreakStmt SWBreakProg LoopCtrl evalSWBreakStmt evalSWBreakProg
  swBreakSlotNotWritten evalSWBreakStmt_preserves_unwritten)
open X86_64CallLinkSem (readLoadWidth LoadWidth ScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth)

/-! ### Statement lists -/

/-- A statement list run in order until a break. -/
def evalListG (a : Call) (space : Nat) :
    List SWBreakStmt → SEnv → World → Gh → SEnv × World × LoopCtrl × Gh
  | [], env, w, g => (env, w, .cont, g)
  | s :: rest, env, w, g =>
    match (evalG a space s env w g).2.2.1 with
    | .brk => evalG a space s env w g
    | .cont => evalListG a space rest (evalG a space s env w g).1 (evalG a space s env w g).2.1
        (evalG a space s env w g).2.2.2

theorem evalListG_cons_cont {a : Call} {space : Nat} {s : SWBreakStmt} {rest : List SWBreakStmt}
    {env : SEnv} {w : World} {g : Gh} {env1 : SEnv} {w1 : World} {g1 : Gh}
    (h : evalG a space s env w g = (env1, w1, .cont, g1)) :
    evalListG a space (s :: rest) env w g = evalListG a space rest env1 w1 g1 := by
  simp only [evalListG, h]

theorem evalListG_cons_brk {a : Call} {space : Nat} {s : SWBreakStmt} {rest : List SWBreakStmt}
    {env : SEnv} {w : World} {g : Gh} {env1 : SEnv} {w1 : World} {g1 : Gh}
    (h : evalG a space s env w g = (env1, w1, .brk, g1)) :
    evalListG a space (s :: rest) env w g = (env1, w1, .brk, g1) := by
  simp only [evalListG, h]

theorem evalListG_pair (a : Call) (space : Nat) (x y : SWBreakStmt) (rest : List SWBreakStmt)
    (env : SEnv) (w : World) (g : Gh) :
    evalListG a space (.pair x y :: rest) env w g = evalListG a space (x :: y :: rest) env w g := by
  rcases hx : evalG a space x env w g with ⟨e1, w1, c1, g1⟩
  cases c1 with
  | brk =>
    have hp : evalG a space (.pair x y) env w g = (e1, w1, .brk, g1) := by simp only [evalG, hx]
    rw [evalListG_cons_brk hp, evalListG_cons_brk hx]
  | cont =>
    have hp : evalG a space (.pair x y) env w g = evalG a space y e1 w1 g1 := by simp only [evalG, hx]
    rw [evalListG_cons_cont hx]
    rcases hy : evalG a space y e1 w1 g1 with ⟨e2, w2, c2, g2⟩
    cases c2 with
    | brk => rw [evalListG_cons_brk (hp.trans hy), evalListG_cons_brk hy]
    | cont => rw [evalListG_cons_cont (hp.trans hy), evalListG_cons_cont hy]

theorem evalListG_single (a : Call) (space : Nat) (s : SWBreakStmt) (env : SEnv) (w : World) (g : Gh) :
    evalListG a space [s] env w g = evalG a space s env w g := by
  rcases h : evalG a space s env w g with ⟨e1, w1, c1, g1⟩
  cases c1 with
  | brk => exact evalListG_cons_brk h
  | cont => rw [evalListG_cons_cont h]; rfl

/-! ### The access check only ever turns off -/

theorem iterG_ok (step : BitVec 64 → SEnv → World → Gh → SEnv × World × LoopCtrl × Gh)
    (hs : ∀ i e w g, (step i e w g).2.2.2.ok = true → g.ok = true) :
    ∀ (base k : Nat) (env : SEnv) (w : World) (g : Gh),
      (iterG step base k env w g).2.2.ok = true → g.ok = true
  | _, 0, _, _, _, h => h
  | base, k+1, env, w, g, h => by
    simp only [iterG] at h
    rcases hr : step (BitVec.ofNat 64 base) env w g with ⟨e1, w1, c1, g1⟩
    rw [hr] at h
    have h1 : g1.ok = true := by
      cases c1 with
      | brk => exact h
      | cont => exact iterG_ok step hs (base+1) k e1 w1 g1 h
    exact hs _ env w g (by rw [hr]; exact h1)

theorem evalG_ok (a : Call) (space : Nat) :
    ∀ (s : SWBreakStmt) (env : SEnv) (w : World) (g : Gh),
      (evalG a space s env w g).2.2.2.ok = true → g.ok = true
  | .nop, _, _, _, h => h
  | .setConst _ _, _, _, _, h => h
  | .copy _ _, _, _, _, h => h
  | .binOp _ _ _ _, _, _, _, h => h
  | .load _ _ _ _ _, _, _, _, h => by
    simp only [evalG, Gh.load, Bool.and_eq_true] at h; exact h.1.1
  | .loadBE _ _ _ _ _, _, _, _, h => by simp [evalG, Gh.fail] at h
  | .store _ _ _ _ _, _, _, _, h => by
    simp only [evalG, Gh.store, Bool.and_eq_true] at h; exact h.1.1
  | .storeBE _ _ _ _ _, _, _, _, h => by simp [evalG, Gh.fail] at h
  | .call _ _ _ _, _, _, _, h => by simp [evalG, Gh.fail] at h
  | .callSW _ _ _ _, _, _, _, h => by simp [evalG, Gh.fail] at h
  | .ifNz c t e, env, w, g, h => by
    simp only [evalG] at h
    split at h
    · exact evalG_ok a space t env w g h
    · exact evalG_ok a space e env w g h
  | .forLoop cnt it body, env, w, g, h => by
    simp only [evalG] at h
    refine iterG_ok _ ?_ 0 _ _ w g h
    intro i e w0 g0 h0
    simp only [stepG] at h0
    rcases hb : evalG a space body e w0 g0 with ⟨e1, w1, c1, g1⟩
    rw [hb] at h0
    apply evalG_ok a space body e w0 g0
    rw [hb]
    cases c1 <;> exact h0
  | .breakIf _, env, w, g, h => by
    simp only [evalG] at h
    split at h <;> exact h
  | .pair x y, env, w, g, h => by
    rcases hx : evalG a space x env w g with ⟨e1, w1, c1, g1⟩
    apply evalG_ok a space x env w g
    rw [hx]
    cases c1 with
    | brk =>
      have : evalG a space (.pair x y) env w g = (e1, w1, .brk, g1) := by simp only [evalG, hx]
      rw [this] at h; exact h
    | cont =>
      have : evalG a space (.pair x y) env w g = evalG a space y e1 w1 g1 := by simp only [evalG, hx]
      rw [this] at h
      exact evalG_ok a space y e1 w1 g1 h

theorem evalListG_ok (a : Call) (space : Nat) :
    ∀ (ss : List SWBreakStmt) (env : SEnv) (w : World) (g : Gh),
      (evalListG a space ss env w g).2.2.2.ok = true → g.ok = true
  | [], _, _, _, h => h
  | s :: rest, env, w, g, h => by
    rcases hs : evalG a space s env w g with ⟨e1, w1, c1, g1⟩
    apply evalG_ok a space s env w g
    rw [hs]
    cases c1 with
    | brk => rw [evalListG_cons_brk hs] at h; exact h
    | cont => rw [evalListG_cons_cont hs] at h; exact evalListG_ok a space rest e1 w1 g1 h

/-! ### Statements without code -/

theorem quiet_eval (a : Call) (space : Nat) (H : Hints) :
    ∀ (s : SWBreakStmt) (env : SEnv) (w : World) (g : Gh), quiet H s = true →
      (evalG a space s env w g).2.1 = w ∧ (evalG a space s env w g).2.2.1 = .cont ∧
      (evalG a space s env w g).2.2.2 = g ∧
      ∀ k, k ∉ written s → (evalG a space s env w g).1 k = env k
  | .nop, _, _, _, _ => ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | .setConst d _, env, w, g, _ => ⟨rfl, rfl, rfl, fun k hk => by
      simp only [written, List.mem_singleton] at hk
      simp [evalG, hk]⟩
  | .copy d _, env, w, g, _ => ⟨rfl, rfl, rfl, fun k hk => by
      simp only [written, List.mem_singleton] at hk
      simp [evalG, hk]⟩
  | .binOp _ d _ _, env, w, g, _ => ⟨rfl, rfl, rfl, fun k hk => by
      simp only [written, List.mem_singleton] at hk
      simp [evalG, hk]⟩
  | .pair x y, env, w, g, h => by
    have h : (quiet H x && quiet H y) = true := h
    simp only [Bool.and_eq_true] at h
    obtain ⟨wx, cx, gx, kx⟩ := quiet_eval a space H x env w g h.1
    rcases hx : evalG a space x env w g with ⟨e1, w1, c1, g1⟩
    rw [hx] at wx cx gx kx
    simp only at wx cx gx kx
    subst wx cx gx
    have hp : evalG a space (.pair x y) env w1 g1 = evalG a space y e1 w1 g1 := by
      simp only [evalG, hx]
    rw [hp]
    obtain ⟨wy, cy, gy, ky⟩ := quiet_eval a space H y e1 w1 g1 h.2
    refine ⟨wy, cy, gy, fun k hk => ?_⟩
    simp only [written, List.mem_append, not_or] at hk
    rw [ky k hk.2, kx k hk.1]
  | .load _ _ _ _ _, _, _, _, h => by cases h
  | .loadBE _ _ _ _ _, _, _, _, h => by cases h
  | .store _ _ _ _ _, _, _, _, h => by cases h
  | .storeBE _ _ _ _ _, _, _, _, h => by cases h
  | .call _ _ _ _, _, _, _, h => by cases h
  | .callSW _ _ _ _, _, _, _, h => by cases h
  | .ifNz _ _ _, _, _, _, h => by cases h
  | .forLoop _ _ _, _, _, _, h => by cases h
  | .breakIf _, _, _, _, h => by cases h

/-! ### Steps that keep the path invariant -/

theorem lookup_set {ps : PS} {k j : Nat} {e e' : E} (h : lookup j (ps.set k e).env = some e') :
    (j = k ∧ e' = e) ∨ (j ≠ k ∧ lookup j ps.env = some e') := by
  simp only [PS.set, lookup_assign] at h
  by_cases hkj : k = j
  · subst hkj
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
    exact Or.inl ⟨rfl, h.symm⟩
  · have hb : (k == j) = false := by simpa using hkj
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    exact Or.inr ⟨Ne.symm hkj, h⟩

theorem Cons.set {L : Layout} {H : Hints} {a : Call} {ps : PS} {c : Ctx} {mem0 mem : SMem}
    {init0 init : Nat → Bool} {env : SEnv} (hc : Cons L H a ps c mem0 init0 env mem init)
    (k : Nat) {e : E} {v : W} (he : e.eval c = v) (hb : ebnd ps.loads.length e) :
    Cons L H a (ps.set k e) c mem0 init0 (X86_64CallLinkSem.updateSlot env k v) mem init := by
  obtain ⟨sv, r0, kn, vl, vs, ld, sd, st, gh, sb, fc⟩ := hc
  refine ⟨sv, r0, kn, vl, ?_, ld, SeedOK.congr sd rfl rfl rfl rfl, st, gh, sb, fc⟩
  intro j e' hj
  rcases lookup_set hj with ⟨rfl, rfl⟩ | ⟨hne, hj'⟩
  · simp only [X86_64CallLinkSem.updateSlot, beq_self_eq_true, ↓reduceIte]
    exact ⟨he, hb⟩
  · have hb' : (j == k) = false := by simpa using hne
    simp only [X86_64CallLinkSem.updateSlot, hb', Bool.false_eq_true, ↓reduceIte]
    exact vs j e' hj'

theorem lookup_drop {ks : List Nat} {k : Nat} {e : E} : ∀ {l : List (Nat × E)},
    lookup k (l.filter fun p => !ks.contains p.1) = some e → k ∉ ks ∧ lookup k l = some e
  | [], h => by cases h
  | (k', v) :: rest, h => by
    by_cases hc : ks.contains k' = true
    · have hm : k' ∈ ks := List.contains_iff_mem.mp hc
      have hf : ((k', v) :: rest).filter (fun p => !ks.contains p.1) =
          rest.filter (fun p => !ks.contains p.1) := by
        simp [hm]
      rw [hf] at h
      obtain ⟨h1, h2⟩ := lookup_drop h
      refine ⟨h1, ?_⟩
      have hne : (k' == k) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro he
        subst he
        exact h1 (List.contains_iff_mem.mp hc)
      simp only [lookup, hne, Bool.false_eq_true, ↓reduceIte]
      exact h2
    · have hm : k' ∉ ks := fun h => hc (List.contains_iff_mem.mpr h)
      have hf : ((k', v) :: rest).filter (fun p => !ks.contains p.1) =
          (k', v) :: rest.filter (fun p => !ks.contains p.1) := by
        simp [hm]
      rw [hf] at h
      by_cases hk : (k' == k) = true
      · simp only [lookup, hk, ↓reduceIte] at h ⊢
        refine ⟨?_, h⟩
        simp only [beq_iff_eq] at hk
        subst hk
        intro hm
        exact hc (List.contains_iff_mem.mpr hm)
      · simp only [Bool.not_eq_true] at hk
        simp only [lookup, hk, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact lookup_drop h

theorem Cons.drop {L : Layout} {H : Hints} {a : Call} {ps : PS} {c : Ctx} {mem0 mem : SMem}
    {init0 init : Nat → Bool} {env : SEnv} (hc : Cons L H a ps c mem0 init0 env mem init)
    (ks : List Nat) {env' : SEnv} (hk : ∀ k, k ∉ ks → env' k = env k) :
    Cons L H a (ps.drop ks) c mem0 init0 env' mem init := by
  obtain ⟨sv, r0, kn, vl, vs, ld, sd, st, gh, sb, fc⟩ := hc
  refine ⟨sv, r0, kn, vl, ?_, ld, SeedOK.congr sd rfl rfl rfl rfl, st, gh, sb, fc⟩
  intro j e hj
  obtain ⟨hn, hl⟩ := lookup_drop hj
  rw [hk j hn]
  exact vs j e hl

theorem Cons.branch {L : Layout} {H : Hints} {a : Call} {ps : PS} {c : Ctx} {mem0 mem : SMem}
    {init0 init : Nat → Bool} {env : SEnv} (hc : Cons L H a ps c mem0 init0 env mem init)
    (b nz : Bool) {e : E} (hf : nzB (e.eval c) = nz) (hb : ebnd ps.loads.length e) :
    Cons L H a (ps.branch b nz e) c mem0 init0 env mem init := by
  obtain ⟨sv, r0, kn, vl, vs, ld, sd, st, gh, sb, fc⟩ := hc
  refine ⟨sv, r0, kn, vl, vs, ld, SeedOK.congr sd rfl rfl rfl rfl, st, gh, sb, ?_⟩
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · exact fc p hp
  · simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨hf, hb⟩

/-- A load the path has made before reads the same value. -/
theorem Cons.loadOld {L : Layout} {H : Hints} {a : Call} {ps : PS} {c : Ctx} {mem0 mem : SMem}
    {init0 init : Nat → Bool} {env : SEnv} (hc : Cons L H a ps c mem0 init0 env mem init)
    (k : Nat) {ad : E} {n j : Nat} {v : W} (hj : findLoad ad n ps.loads = some j)
    (hv : loadAt a c.s (ad.eval c) n = some v) :
    Cons L H a (ps.set k (.val j)) c mem0 init0 (X86_64CallLinkSem.updateSlot env k v) mem init := by
  obtain ⟨q, hq, h1, h2⟩ := findLoad_spec hj
  have hl := (hc.loads j q hq).2
  rw [← h2, ← norm_eq_eval (c := c) h1] at hv
  rw [hv] at hl
  have hjl : j < ps.loads.length := (List.getElem?_eq_some_iff.mp hq).1
  exact hc.set k (e := .val j) (show c.vals.getD j 0 = v from (Option.some.inj hl).symm) hjl

/-- A first load of an address extends the path's load values. -/
theorem Cons.loadNew {L : Layout} {H : Hints} {a : Call} {ps : PS} {c : Ctx} {mem0 mem : SMem}
    {init0 init : Nat → Bool} {env : SEnv} (hc : Cons L H a ps c mem0 init0 env mem init)
    (hst : ps.stores = []) (k : Nat) {ad : E} {n : Nat} {v : W}
    (hb : ebnd ps.loads.length ad) (hv : loadAt a c.s (ad.eval c) n = some v) :
    Cons L H a {ps.set k (.val ps.loads.length) with
        loads := ps.loads ++ [(ad, n)], seedL := ps.seedL ++ [(ad, n)]}
      {c with vals := c.vals ++ [v]} mem0 init0 (X86_64CallLinkSem.updateSlot env k v) mem init := by
  have hn := hc.vlen
  have ext : ∀ e, ebnd ps.loads.length e → e.eval {c with vals := c.vals ++ [v]} = e.eval c :=
    fun e he => eval_ext c [v] (by omega) e he
  have getl : (c.vals ++ [v]).getD ps.loads.length 0 = v := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [hn]
  refine ⟨hc.saved, hc.rel0, hc.known, by simp [hn], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j e hj
    rcases lookup_set (ps := ps) hj with ⟨rfl, rfl⟩ | ⟨hne, hj'⟩
    · simp only [X86_64CallLinkSem.updateSlot, beq_self_eq_true, ↓reduceIte]
      refine ⟨getl, ?_⟩
      simp only [ebnd, List.length_append, List.length_singleton]
      omega
    · have hb' : (j == k) = false := by simpa using hne
      simp only [X86_64CallLinkSem.updateSlot, hb', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hc.vals j e hj'
      refine ⟨(ext e h2).trans h1, ?_⟩
      simp only [List.length_append, List.length_singleton]
      exact ebnd_mono (by omega) e h2
  · intro i q hq
    simp only at hq
    by_cases hi : i < ps.loads.length
    · rw [List.getElem?_append_left hi] at hq
      obtain ⟨h1, h2⟩ := hc.loads i q hq
      refine ⟨h1, ?_⟩
      rw [eval_ext c [v] (by omega) q.1 (ebnd_mono (Nat.le_of_lt hi) q.1 h1), h2]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < c.vals.length by omega)]
    · rw [List.getElem?_append_right (by omega)] at hq
      have hi' : i = ps.loads.length := by
        rcases Nat.lt_or_ge (i - ps.loads.length) 1 with h | h
        · omega
        · rw [List.getElem?_eq_none (by simp; omega)] at hq; cases hq
      subst hi'
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hq
      subst hq
      refine ⟨hb, ?_⟩
      show loadAt a c.s (ad.eval {c with vals := c.vals ++ [v]}) n = _
      rw [ext ad hb, hv, getl]
  · obtain ⟨l1, l2, l3, l4⟩ := hc.seeds
    refine ⟨by simp [l1], ?_, l3, l4⟩
    intro i p q hp hq
    simp only at hp hq
    by_cases hi : i < ps.loads.length
    · rw [List.getElem?_append_left (by omega)] at hp
      rw [List.getElem?_append_left hi] at hq
      exact l2 i p q hp hq
    · rw [List.getElem?_append_right (by omega)] at hp
      rw [List.getElem?_append_right (by omega)] at hq
      rw [l1] at hp
      rw [hp] at hq
      cases hq
      exact ⟨rfl, rfl⟩
  · show mem = applySt {c with vals := c.vals ++ [v]} ps.stores mem0
    rw [hst]; have := hc.stores; rw [hst] at this; exact this
  · show init = initSt a {c with vals := c.vals ++ [v]} ps.stores init0
    rw [hst]; have := hc.ghost; rw [hst] at this; exact this
  · intro q hq
    have hq' : q ∈ ps.stores := hq
    rw [hst] at hq'
    cases hq'
  · intro p hp
    obtain ⟨h1, h2⟩ := hc.facts p hp
    refine ⟨by rw [ext p.1 h2]; exact h1, ?_⟩
    simp only [List.length_append, List.length_singleton]
    exact ebnd_mono (by omega) p.1 h2

/-- A source store inside scratch. -/
theorem Cons.store {L : Layout} {H : Hints} {a : Call} {ps : PS} {c : Ctx} {mem0 mem : SMem}
    {init0 init : Nat → Bool} {env : SEnv} (hc : Cons L H a ps c mem0 init0 env mem init)
    {ad : E} {n : Nat} {ev : E} (hba : ebnd ps.loads.length ad) (hbv : ebnd ps.loads.length ev)
    (hfit : storeFits a (L.space a.m) (ad.eval c) n = true) (hn : n = 1 ∨ n = 8) :
    Cons L H a (ps.store ad n ev) c mem0 init0 env
      (writeStoreWidth mem (ad.eval c) (widthOfStore n) (ev.eval c))
      (fun j => init j || ((ad.eval c).toNat - (a.ctx.toNat + 16) ≤ j &&
        j < (ad.eval c).toNat - (a.ctx.toNat + 16) + n)) := by
  obtain ⟨sv, r0, kn, vl, vs, ld, sd, st, gh, sb, fc⟩ := hc
  refine ⟨sv, r0, kn, vl, vs, ld, ?_, ?_, ?_, ?_, fc⟩
  · obtain ⟨l1, l2, l3, l4⟩ := sd
    refine ⟨l1, l2, by simp [PS.store, l3], ?_⟩
    intro i p q hp hq
    simp only [PS.store] at hp hq
    by_cases hi : i < ps.stores.length
    · rw [List.getElem?_append_left (by omega)] at hp
      rw [List.getElem?_append_left hi] at hq
      exact l4 i p q hp hq
    · rw [List.getElem?_append_right (by omega)] at hp
      rw [List.getElem?_append_right (by omega)] at hq
      have hi' : i - ps.stores.length = 0 := by
        rcases Nat.lt_or_ge (i - ps.stores.length) 1 with h | h
        · omega
        · rw [List.getElem?_eq_none (by simp; omega)] at hq; cases hq
      rw [l3, hi'] at hp
      rw [hi'] at hq
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hq
      subst hp hq
      exact ⟨rfl, rfl⟩
  · simp only [PS.store]
    rw [applySt_snoc, st]
  · simp only [PS.store]
    rw [initSt_snoc, gh]
  · intro q hq
    simp only [PS.store, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact sb q hq
    · exact ⟨hba, hbv, hfit, hn⟩

/-- The path that starts at a sync point. -/
theorem lookup_fresh {H : Hints} {k : Nat} {e : E} : ∀ {live : List Nat},
    lookup k (live.filterMap fun j => (H.loc j).start.map fun e => (j, e)) = some e →
      k ∈ live ∧ (H.loc k).start = some e
  | [], h => by cases h
  | j :: rest, h => by
    simp only [List.filterMap_cons] at h
    cases hs : (H.loc j).start with
    | none =>
      rw [hs] at h
      simp only [Option.map_none] at h
      obtain ⟨h1, h2⟩ := lookup_fresh h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩
    | some e' =>
      rw [hs] at h
      simp only [Option.map_some, lookup] at h
      by_cases hjk : (j == k) = true
      · simp only [hjk, ↓reduceIte, Option.some.injEq] at h
        simp only [beq_iff_eq] at hjk
        subst hjk h
        exact ⟨List.mem_cons_self .., hs⟩
      · simp only [Bool.not_eq_true] at hjk
        simp only [hjk, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨h1, h2⟩ := lookup_fresh h
        exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem fresh_cons {L : Layout} {H : Hints} {a : Call} {pc : Nat} {live : List Nat} {env : SEnv}
    {mem : SMem} {init : Nat → Bool} {s : Cpu} (hsim : Sim L H a live env mem init s) :
    Cons L H a (fresh H pc live) ⟨s, [], []⟩ mem init env mem init := by
  refine ⟨hsim.saved, hsim.mem, ?_, rfl, ?_, ?_, ⟨rfl, ?_, rfl, ?_⟩, rfl, rfl, ?_, ?_⟩
  · intro k hk
    simp only [fresh, List.mem_filterMap] at hk
    obtain ⟨j, hj, hjk⟩ := hk
    have hh := hsim.slots j hj
    unfold Holds at hh
    split at hjk
    · rename_i d hloc
      cases hjk
      rw [hloc] at hh
      obtain ⟨_, hs⟩ := hh
      show (s.stack (48+d)).isSome = true
      rw [hs]; rfl
    · cases hjk
  · intro k e hk
    obtain ⟨hm, hst⟩ := lookup_fresh hk
    have hh := hsim.slots k hm
    unfold Holds at hh
    unfold SLoc.start at hst
    split at hst
    · rename_i r hloc
      cases hst
      rw [hloc] at hh
      exact ⟨hh, trivial⟩
    · rename_i d hloc
      cases hst
      rw [hloc] at hh
      refine ⟨?_, trivial⟩
      show (s.stack (48+d)).getD 0 = env k
      rw [hh.2]; rfl
    · rename_i v hloc
      cases hst
      rw [hloc] at hh
      exact ⟨hh.symm, trivial⟩
    · cases hst
    · cases hst
  · intro i q hq; cases hq
  · intro i p q hp; cases hp
  · intro i p q hp; cases hp
  · intro q hq; cases hq
  · intro p hp; cases hp

/-! ### Soundness of the walk -/

theorem Begin.congr {L : Layout} {codes : List Code} {a : Call} {ps q : PS} {c : Ctx}
    (h : Begin L codes a ps c) (he : q.entry = ps.entry) (hp : q.pc0 = ps.pc0) : Begin L codes a q c := by
  unfold Begin at h ⊢
  rw [he, hp]
  exact h

theorem pstart_congr {L : Layout} {a : Call} {ps q : PS} {c : Ctx} (he : q.entry = ps.entry) :
    pstart L a q c = pstart L a ps c := by
  unfold pstart
  rw [he]

theorem evalListG_congr {a : Call} {space : Nat} {s s' : SWBreakStmt} (rest : List SWBreakStmt)
    {env : SEnv} {w : World} {g : Gh} (h : evalG a space s env w g = evalG a space s' env w g) :
    evalListG a space (s :: rest) env w g = evalListG a space (s' :: rest) env w g := by
  simp only [evalListG, h]

theorem lw_width {lw' : LoadWidth} {n : Nat} (h : lw lw' = some n) : lw'.byteWidth = n := by
  cases lw' <;> simp [lw] at h <;> simp [h]

theorem sw_width {sw' : StoreWidth} {n : Nat} (h : sw sw' = some n) :
    sw'.byteWidth = n ∧ widthOfStore n = sw' ∧ (n = 1 ∨ n = 8) := by
  cases sw' <;> simp [sw] at h <;> subst h <;> simp [widthOfStore]

theorem srcAddr_eval {ps : PS} {b i : Nat} {ad : E} (h : srcAddr ps b i = some ad) :
    ∃ eb ei, ps.val b = some eb ∧ ps.val i = some ei ∧ ad = .alu .add eb ei := by
  unfold srcAddr at h
  split at h
  · rename_i eb ei hb hi
    cases h
    exact ⟨eb, ei, hb, hi, rfl⟩
  · cases h

theorem body_keeps {a : Call} {space : Nat} {slot : Nat} {body : SWBreakStmt}
    (h : swBreakSlotNotWritten slot body = true) (env : SEnv) (w : World) (g : Gh) :
    (evalG a space body env w g).1 slot = env slot := by
  have := evalG_agree a space body env w g
  have hk := evalSWBreakStmt_preserves_unwritten [] slot body env w h
  rw [this] at hk
  exact hk

theorem loop_cnt_ne {L : Layout} {codes : List Code} {H : Hints} {ret fuel : Nat} {li : LoopInfo}
    {cnt it : Nat} {body : SWBreakStmt} (h : loop L codes H ret fuel li cnt it body = true) : cnt ≠ it := by
  cases fuel with
  | zero => cases h
  | succ f =>
    simp only [loop, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact h.1.1.1

section
variable (L : Layout) (codes : List Code) (H : Hints) (a : Call) (ret : Nat)

/-- Where a walk ends for a source result: the epilogue, the loop head after
the counter step, or the loop exit after a break. -/
def Lands (lc : Option LoopCtx) (after : After) (r : SEnv × World × LoopCtrl × Gh) (t : Cpu) : Prop :=
  match r.2.2.1, after, lc with
  | .cont, .done, _ => t.pc = H.epi ∧ Sim L H a [ret] r.1 r.2.1.mem r.2.2.2.init t
  | .cont, .back, some c => t.pc = c.info.head ∧
      Sim L H a c.info.live (X86_64CallLinkSem.updateSlot r.1 c.iter (r.1 c.iter + 1)) r.2.1.mem
        r.2.2.2.init t
  | .brk, _, some c => t.pc = c.info.exit ∧ Sim L H a c.info.exitLive r.1 r.2.1.mem r.2.2.2.init t
  | _, _, _ => False

/-- Soundness of `walk` at one fuel. -/
def WalkOK (fuel : Nat) : Prop :=
  ∀ (lc : Option LoopCtx) (ss : List SWBreakStmt) (after : After) (ps : PS),
    walk L codes H ret fuel lc ss after ps = true →
    ∀ (c : Ctx) (mem0 : SMem) (init0 : Nat → Bool) (env : SEnv) (w : World) (g : Gh),
      Cons L H a ps c mem0 init0 env w.mem g.init → Begin L codes a ps c →
      (evalListG a (L.space a.m) ss env w g).2.2.2.ok = true →
      ∃ n t, Path L a n (pstart L a ps c) t ∧
        Lands L H a ret lc after (evalListG a (L.space a.m) ss env w g) t

/-- Soundness of `loop` at one fuel, from the head after `k` iterations. -/
def LoopOK (fuel : Nat) : Prop :=
  ∀ (li : LoopInfo) (cnt it : Nat) (body : SWBreakStmt),
    loop L codes H ret fuel li cnt it body = true →
    ∀ (m k : Nat) (env : SEnv) (w : World) (g : Gh) (s : Cpu),
      m = (env cnt).toNat - k → k ≤ (env cnt).toNat → env it = BitVec.ofNat 64 k →
      s.pc = li.head → Sim L H a li.live env w.mem g.init s →
      (iterG (stepG (evalG a (L.space a.m) body) it) k m env w g).2.2.ok = true →
      ∃ n t, Path L a n s t ∧ t.pc = li.exit ∧
        Sim L H a li.exitLive (iterG (stepG (evalG a (L.space a.m) body) it) k m env w g).1
          (iterG (stepG (evalG a (L.space a.m) body) it) k m env w g).2.1.mem
          (iterG (stepG (evalG a (L.space a.m) body) it) k m env w g).2.2.init t

end

theorem stepG_ok (a : Call) (space : Nat) (body : SWBreakStmt) (it : Nat) :
    ∀ (i : BitVec 64) (e : SEnv) (w0 : World) (g0 : Gh),
      (stepG (evalG a space body) it i e w0 g0).2.2.2.ok = true → g0.ok = true := by
  intro i e w0 g0 h0
  simp only [stepG] at h0
  rcases hb0 : evalG a space body e w0 g0 with ⟨e2, w2, c2, g2⟩
  rw [hb0] at h0
  apply evalG_ok a space body e w0 g0
  rw [hb0]
  cases c2 <;> exact h0

theorem loop_step {L : Layout} {codes : List Code} {H : Hints} {a : Call} {ret : Nat}
    (hprog : program L = codes) (hv : valid L a = true) {fuel : Nat}
    (ihw : WalkOK L codes H a ret fuel) : LoopOK L codes H a ret (fuel+1) := by
  intro li cnt it body h
  simp only [loop, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨hci, hnc⟩, hni⟩, h⟩ := h
  split at h
  · rename_i ei ec ps' hpc' cc f hvi hvc hpr
    simp only [Bool.and_eq_true] at h
    obtain ⟨_, h⟩ := h
    split at h
    · rename_i b hdec
      simp only [Bool.and_eq_true] at h
      obtain ⟨hexit, hbody⟩ := h
      intro m
      induction m with
      | zero =>
        intro k env w g s hm hk hit hpc hsim hok
        have hc0 := fresh_cons (pc := li.head) hsim
        obtain ⟨hs1, eq1⟩ := probe_spec hpr hc0.seeds
        have hc1 := hc0.reseed hs1 eq1
        have hkN : k = (env cnt).toNat := by omega
        have hei : ei.eval ⟨s, [], []⟩ = env it := (hc0.vals it ei hvi).1
        have hecv : ec.eval ⟨s, [], []⟩ = env cnt := (hc0.vals cnt ec hvc).1
        have hgo : nzB ((srcOp .ult ei ec).eval ⟨s, [], []⟩) = false := by
          rw [srcOp_eval, hei, hecv, hit, hkN, BitVec.ofNat_toNat, BitVec.setWidth_eq]
          simp [nzB, X86_64CallLinkSem.evalScalarBinOp, BitVec.ult]
        have hb1 : ebnd ps'.loads.length (srcOp .ult ei ec) :=
          srcOp_bnd _ (hc1.vals it ei (by rw [eq1]; exact hvi)).2 (hc1.vals cnt ec (by rw [eq1]; exact hvc)).2
        have hc2 := hc1.branch (!b) false hgo hb1
        have hbeg : Begin L codes a (ps'.branch (!b) false (srcOp .ult ei ec)) ⟨s, [], []⟩ := by
          unfold Begin
          have he : ps'.entry = false := by rw [eq1]; rfl
          have hp : ps'.pc0 = li.head := by rw [eq1]; rfl
          simp only [PS.branch, he, Bool.false_eq_true, ite_false, hp]
          exact hpc
        obtain ⟨n, t, hp, htpc, hs⟩ := syncTo_sound hprog hv hexit hc2 hbeg
        refine ⟨n, t, ?_, htpc, hs⟩
        have : pstart L a (ps'.branch (!b) false (srcOp .ult ei ec)) ⟨s, [], []⟩ = s := by
          unfold pstart
          have he : ps'.entry = false := by rw [eq1]; rfl
          simp only [PS.branch, he, Bool.false_eq_true, ite_false]
        rw [this] at hp
        exact hp
      | succ m ih =>
        intro k env w g s hm hk hit hpc hsim hok
        have hc0 := fresh_cons (pc := li.head) hsim
        obtain ⟨hs1, eq1⟩ := probe_spec hpr hc0.seeds
        have hc1 := hc0.reseed hs1 eq1
        have hkN : k < (env cnt).toNat := by omega
        have hei : ei.eval ⟨s, [], []⟩ = env it := (hc0.vals it ei hvi).1
        have hecv : ec.eval ⟨s, [], []⟩ = env cnt := (hc0.vals cnt ec hvc).1
        have hgo : nzB ((srcOp .ult ei ec).eval ⟨s, [], []⟩) = true := by
          rw [srcOp_eval, hei, hecv, hit]
          have hlt : BitVec.ofNat 64 k < env cnt := by
            rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            exact hkN
          simp [nzB, X86_64CallLinkSem.evalScalarBinOp, BitVec.ult_iff_lt, hlt]
        have hb1 : ebnd ps'.loads.length (srcOp .ult ei ec) :=
          srcOp_bnd _ (hc1.vals it ei (by rw [eq1]; exact hvi)).2 (hc1.vals cnt ec (by rw [eq1]; exact hvc)).2
        have hc2 := hc1.branch b true hgo hb1
        have he : ps'.entry = false := by rw [eq1]; rfl
        have hbeg : Begin L codes a (ps'.branch b true (srcOp .ult ei ec)) ⟨s, [], []⟩ := by
          unfold Begin
          have hp : ps'.pc0 = li.head := by rw [eq1]; rfl
          simp only [PS.branch, he, Bool.false_eq_true, ite_false, hp]
          exact hpc
        have hps : pstart L a (ps'.branch b true (srcOp .ult ei ec)) ⟨s, [], []⟩ = s := by
          unfold pstart
          simp only [PS.branch, he, Bool.false_eq_true, ite_false]
        -- the body from the head
        rcases hev : evalG a (L.space a.m) body env w g with ⟨e1, w1, c1, g1⟩
        have hokb : (evalListG a (L.space a.m) [body] env w g).2.2.2.ok = true := by
          rw [evalListG_single, hev]
          show g1.ok = true
          cases c1 with
          | brk =>
            have hstep : stepG (evalG a (L.space a.m) body) it (BitVec.ofNat 64 k) env w g =
                (e1, w1, .brk, g1) := by simp only [stepG, hev]
            simp only [iterG, hstep] at hok
            exact hok
          | cont =>
            have hstep : stepG (evalG a (L.space a.m) body) it (BitVec.ofNat 64 k) env w g =
                (X86_64CallLinkSem.updateSlot e1 it (BitVec.ofNat 64 k + 1#64), w1, .cont, g1) := by
              simp only [stepG, hev]
            simp only [iterG, hstep] at hok
            exact iterG_ok _ (stepG_ok a (L.space a.m) body it) _ _ _ _ _ hok
        obtain ⟨n1, t1, hp1, hl1⟩ := ihw (some ⟨li, it⟩) [body] .back _ hbody ⟨s, [], []⟩ w.mem g.init env w g
          hc2 hbeg hokb
        rw [hps] at hp1
        rw [evalListG_single, hev] at hl1
        cases c1 with
        | brk =>
          have hstep : stepG (evalG a (L.space a.m) body) it (BitVec.ofNat 64 k) env w g =
              (e1, w1, .brk, g1) := by simp only [stepG, hev]
          simp only [Lands] at hl1
          obtain ⟨htpc, hs⟩ := hl1
          refine ⟨n1, t1, hp1, htpc, ?_⟩
          simp only [iterG, hstep]
          exact hs
        | cont =>
          have hstep : stepG (evalG a (L.space a.m) body) it (BitVec.ofNat 64 k) env w g =
              (X86_64CallLinkSem.updateSlot e1 it (BitVec.ofNat 64 k + 1#64), w1, .cont, g1) := by
            simp only [stepG, hev]
          simp only [Lands] at hl1
          obtain ⟨htpc, hs⟩ := hl1
          have he1 : e1 it = BitVec.ofNat 64 k := by
            have := body_keeps (a := a) (space := L.space a.m) hni env w g
            rw [hev] at this
            exact this.trans hit
          rw [he1] at hs
          have hcnt : (X86_64CallLinkSem.updateSlot e1 it (BitVec.ofNat 64 k + 1#64)) cnt = env cnt := by
            simp only [X86_64CallLinkSem.updateSlot]
            rw [show (cnt == it) = false from by simpa using hci]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have := body_keeps (a := a) (space := L.space a.m) hnc env w g
            rw [hev] at this
            exact this
          have hit' : (X86_64CallLinkSem.updateSlot e1 it (BitVec.ofNat 64 k + 1#64)) it =
              BitVec.ofNat 64 (k+1) := by
            simp only [X86_64CallLinkSem.updateSlot, beq_self_eq_true, ↓reduceIte]
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          have hok2 : (iterG (stepG (evalG a (L.space a.m) body) it) (k+1) m
              (X86_64CallLinkSem.updateSlot e1 it (BitVec.ofNat 64 k + 1#64)) w1 g1).2.2.ok = true := by
            simp only [iterG, hstep] at hok
            exact hok
          obtain ⟨n2, t2, hp2, htpc2, hs2⟩ := ih (k+1) _ w1 g1 t1 (by rw [hcnt]; omega)
            (by rw [hcnt]; omega) hit' htpc hs hok2
          refine ⟨n1 + n2, t2, hp1.cat hp2, htpc2, ?_⟩
          simp only [iterG, hstep]
          exact hs2
    · simp at h
  · simp at h


theorem walk_step {L : Layout} {codes : List Code} {H : Hints} {a : Call} {ret : Nat}
    (hprog : program L = codes) (hv : valid L a = true) {fuel : Nat}
    (ihw : WalkOK L codes H a ret fuel) (ihl : LoopOK L codes H a ret fuel) :
    WalkOK L codes H a ret (fuel+1) := by
  intro lc ss after ps h c mem0 init0 env w g hc hb hok
  cases ss with
  | nil =>
    simp only [walk] at h
    split at h
    · rename_i cx
      split at h
      · rename_i e he
        have hve := hc.vals cx.iter e he
        have hc' := hc.set cx.iter (e := .alu .add e (.lit 1)) (v := env cx.iter + 1)
          (by show evalAluOp .add (e.eval c) 1 = _; rw [hve.1]; rfl) ⟨hve.2, trivial⟩
        obtain ⟨n, t, hp, hpc, hs⟩ := syncTo_sound hprog hv h hc' hb
        exact ⟨n, t, hp, by simp only [Lands, evalListG]; exact ⟨hpc, hs⟩⟩
      · cases h
    · obtain ⟨n, t, hp, hpc, hs⟩ := syncTo_sound hprog hv h hc hb
      exact ⟨n, t, hp, by simp only [Lands, evalListG]; exact ⟨hpc, hs⟩⟩
    · cases h
  | cons s rest =>
    cases s with
    | pair x y =>
      simp only [walk] at h
      rw [evalListG_pair] at hok ⊢
      exact ihw lc (x :: y :: rest) after ps h c mem0 init0 env w g hc hb hok
    | nop =>
      simp only [walk] at h
      rw [evalListG_cons_cont (show evalG a (L.space a.m) .nop env w g = (env, w, .cont, g) from rfl)]
        at hok ⊢
      exact ihw lc rest after ps h c mem0 init0 env w g hc hb hok
    | setConst d v =>
      simp only [walk] at h
      rw [evalListG_cons_cont (show evalG a (L.space a.m) (.setConst d v) env w g =
        (X86_64CallLinkSem.updateSlot env d v, w, .cont, g) from rfl)] at hok ⊢
      exact ihw lc rest after _ h c mem0 init0 _ w g (hc.set d rfl trivial) hb hok
    | copy d x =>
      simp only [walk] at h
      split at h
      · rename_i e he
        have hve := hc.vals x e he
        rw [evalListG_cons_cont (show evalG a (L.space a.m) (.copy d x) env w g =
          (X86_64CallLinkSem.updateSlot env d (env x), w, .cont, g) from rfl)] at hok ⊢
        exact ihw lc rest after _ h c mem0 init0 _ w g (hc.set d hve.1 hve.2) hb hok
      · cases h
    | binOp op d x y =>
      simp only [walk] at h
      split at h
      · rename_i ex ey hx hy
        have hvx := hc.vals x ex hx
        have hvy := hc.vals y ey hy
        rw [evalListG_cons_cont (show evalG a (L.space a.m) (.binOp op d x y) env w g =
          (X86_64CallLinkSem.updateSlot env d (X86_64CallLinkSem.evalScalarBinOp op (env x) (env y)), w,
            .cont, g) from rfl)] at hok ⊢
        exact ihw lc rest after _ h c mem0 init0 _ w g
          (hc.set d (by rw [srcOp_eval, hvx.1, hvy.1]) (srcOp_bnd op hvx.2 hvy.2)) hb hok
      · cases h
    | load rc lwid d b i =>
      cases rc with
      | mmioVolatile => simp only [walk] at h; cases h
      | ram =>
        simp only [walk] at h
        split at h
        · rename_i ad n hsa hlw
          split at h
          · rename_i ps' hpl
            obtain ⟨eb, ei, hb', hi', rfl⟩ := srcAddr_eval hsa
            have hvb := hc.vals b eb hb'
            have hvi := hc.vals i ei hi'
            have hae : (E.alu .add eb ei).eval c = env b + env i := by
              show evalAluOp .add (eb.eval c) (ei.eval c) = _
              rw [hvb.1, hvi.1]; rfl
            have hab : ebnd ps.loads.length (.alu .add eb ei) := ⟨hvb.2, hvi.2⟩
            have hstep : evalG a (L.space a.m) (.load .ram lwid d b i) env w g =
                (X86_64CallLinkSem.updateSlot env d (readLoadWidth w.mem (env b + env i) lwid), w, .cont,
                  g.load a (L.space a.m) .ram (env b + env i) lwid.byteWidth) := rfl
            rw [evalListG_cons_cont hstep] at hok ⊢
            have hok1 := evalListG_ok a (L.space a.m) rest _ _ _ hok
            simp only [Gh.load, Bool.and_eq_true] at hok1
            obtain ⟨_, hfit⟩ := hok1
            rw [lw_width hlw] at hfit
            unfold PS.load at hpl
            split at hpl
            · cases hpl
            · rename_i hst
              have hst' : ps.stores = [] := by simpa using hst
              have hmem : w.mem = mem0 := by rw [hc.stores, hst']; rfl
              have hinit : g.init = init0 := by rw [hc.ghost, hst']; rfl
              have hval : loadAt a c.s ((E.alu .add eb ei).eval c) n =
                  some (readLoadWidth w.mem (env b + env i) lwid) := by
                rw [hae]
                exact loadAt_src hv hc.saved.size (by rw [hmem, hinit]; exact hc.rel0) hlw hfit
              split at hpl
              · rename_i j hj
                cases hpl
                exact ihw lc rest after _ h c mem0 init0 _ w _ (hc.loadOld d hj hval) hb hok
              · rename_i hj
                cases hpl
                exact ihw lc rest after _ h
                  {c with vals := c.vals ++ [readLoadWidth w.mem (env b + env i) lwid]} mem0 init0 _ w _
                  (hc.loadNew hst' d hab hval) hb hok
          · cases h
        · cases h
    | loadBE _ _ _ _ _ => simp only [walk] at h; cases h
    | store rc swid b i v =>
      cases rc with
      | mmioVolatile => simp only [walk] at h; cases h
      | ram =>
        simp only [walk] at h
        split at h
        · rename_i ad n ev hsa hsw hev
          obtain ⟨eb, ei, hb', hi', rfl⟩ := srcAddr_eval hsa
          have hvb := hc.vals b eb hb'
          have hvi := hc.vals i ei hi'
          have hvv := hc.vals v ev hev
          have hae : (E.alu .add eb ei).eval c = env b + env i := by
            show evalAluOp .add (eb.eval c) (ei.eval c) = _
            rw [hvb.1, hvi.1]; rfl
          obtain ⟨hbw, hwos, hn⟩ := sw_width hsw
          subst hbw
          have hstep : evalG a (L.space a.m) (.store .ram swid b i v) env w g =
              (env, {mem := writeStoreWidth w.mem (env b + env i) swid (env v)}, .cont,
                g.store a (L.space a.m) .ram (env b + env i) swid.byteWidth) := rfl
          rw [evalListG_cons_cont hstep] at hok ⊢
          have hok1 := evalListG_ok a (L.space a.m) rest _ _ _ hok
          simp only [Gh.store, Bool.and_eq_true] at hok1
          obtain ⟨_, hfit⟩ := hok1
          have hcs := hc.store (ad := E.alu .add eb ei) (ev := ev) ⟨hvb.2, hvi.2⟩ hvv.2
            (by rw [hae]; exact hfit) hn
          rw [hae, hvv.1, hwos] at hcs
          exact ihw lc rest after _ h c mem0 init0 env _ _ hcs hb hok
        · cases h
    | storeBE _ _ _ _ _ => simp only [walk] at h; cases h
    | call _ _ _ _ => simp only [walk] at h; cases h
    | callSW _ _ _ _ => simp only [walk] at h; cases h
    | ifNz cnd t e =>
      simp only [walk] at h
      split at h
      · rename_i hq
        simp only [Bool.and_eq_true] at hq
        have hsel : evalG a (L.space a.m) (.ifNz cnd t e) env w g =
            evalG a (L.space a.m) (if env cnd != 0#64 then t else e) env w g := by
          simp only [evalG]
          split <;> rfl
        have hq' : quiet H (if env cnd != 0#64 then t else e) = true := by
          split
          · exact hq.1
          · exact hq.2
        have hsub : ∀ k, k ∈ written (if env cnd != 0#64 then t else e) → k ∈ written t ++ written e := by
          intro k hk
          split at hk
          · exact List.mem_append_left _ hk
          · exact List.mem_append_right _ hk
        obtain ⟨hw', hc', hg', hk⟩ := quiet_eval a (L.space a.m) H _ env w g hq'
        rcases hres : evalG a (L.space a.m) (if env cnd != 0#64 then t else e) env w g with
          ⟨e1, w1, c1, g1⟩
        rw [hres] at hw' hc' hg' hk
        simp only at hw' hc' hg'
        subst hw' hc' hg'
        rw [evalListG_cons_cont (hsel.trans hres)] at hok ⊢
        exact ihw lc rest after _ h c mem0 init0 e1 w1 g1
          (hc.drop _ fun k hk' => hk k fun hm => hk' (hsub k hm)) hb hok
      · split at h
        · rename_i ec hec
          have hve := hc.vals cnd ec hec
          split at h
          · rename_i v hnv
            have hcv : env cnd = v := by
              rw [← hve.1, ← norm_eval c ec, hnv]; rfl
            have hsel : evalG a (L.space a.m) (.ifNz cnd t e) env w g =
                evalG a (L.space a.m) (if v != 0 then t else e) env w g := by
              simp only [evalG, hcv]
              show _ = evalG a (L.space a.m) (if (v != 0#64) = true then t else e) env w g
              by_cases hv0 : (v != 0#64) = true
              · simp only [hv0, ↓reduceIte]
              · simp only [hv0, Bool.false_eq_true, ↓reduceIte]
            rw [evalListG_congr rest hsel] at hok ⊢
            exact ihw lc _ after ps h c mem0 init0 env w g hc hb hok
          · split at h
            · rename_i ps' here cc f hpr
              split at h
              · rename_i b hdec
                simp only [Bool.and_eq_true] at h
                obtain ⟨ht, he'⟩ := h
                obtain ⟨hs1, eq1⟩ := probe_spec hpr hc.seeds
                have hc1 := hc.reseed hs1 eq1
                have hent : ps'.entry = ps.entry := by rw [eq1]
                have hp0 : ps'.pc0 = ps.pc0 := by rw [eq1]
                have hbnd : ebnd ps'.loads.length ec := by
                  have : ps'.loads = ps.loads := by rw [eq1]
                  rw [this]; exact hve.2
                by_cases hz : (env cnd != 0#64) = true
                · have hsel : evalG a (L.space a.m) (.ifNz cnd t e) env w g =
                      evalG a (L.space a.m) t env w g := by
                    simp only [evalG, hz, ↓reduceIte]
                  rw [evalListG_congr rest hsel] at hok ⊢
                  have hf : nzB (ec.eval c) = true := by rw [hve.1]; exact hz
                  obtain ⟨n, t', hp, hl⟩ := ihw lc (t :: rest) after _ ht c mem0 init0 env w g
                    (hc1.branch b true hf hbnd) (Begin.congr hb hent hp0) hok
                  rw [pstart_congr (q := ps'.branch b true ec) hent] at hp
                  exact ⟨n, t', hp, hl⟩
                · have hsel : evalG a (L.space a.m) (.ifNz cnd t e) env w g =
                      evalG a (L.space a.m) e env w g := by
                    simp only [evalG, hz, Bool.false_eq_true, ↓reduceIte]
                  rw [evalListG_congr rest hsel] at hok ⊢
                  have hf : nzB (ec.eval c) = false := by
                    rw [hve.1]; simpa [nzB] using hz
                  obtain ⟨n, t', hp, hl⟩ := ihw lc (e :: rest) after _ he' c mem0 init0 env w g
                    (hc1.branch (!b) false hf hbnd) (Begin.congr hb hent hp0) hok
                  rw [pstart_congr (q := ps'.branch (!b) false ec) hent] at hp
                  exact ⟨n, t', hp, hl⟩
              · cases h
            · cases h
        · cases h
    | breakIf cnd =>
      simp only [walk] at h
      split at h
      · rename_i cx ec ps' here cc f hec hpr
        split at h
        · rename_i b hdec
          simp only [Bool.and_eq_true] at h
          obtain ⟨hx, hr⟩ := h
          obtain ⟨hs1, eq1⟩ := probe_spec hpr hc.seeds
          have hc1 := hc.reseed hs1 eq1
          have hve := hc.vals cnd ec hec
          have hent : ps'.entry = ps.entry := by rw [eq1]
          have hp0 : ps'.pc0 = ps.pc0 := by rw [eq1]
          have hbnd : ebnd ps'.loads.length ec := by
            have : ps'.loads = ps.loads := by rw [eq1]
            rw [this]; exact hve.2
          by_cases hz : (env cnd != 0#64) = true
          · have hstep : evalG a (L.space a.m) (.breakIf cnd) env w g = (env, w, .brk, g) := by
              simp only [evalG, hz, ↓reduceIte]
            rw [evalListG_cons_brk hstep]
            have hf : nzB (ec.eval c) = true := by rw [hve.1]; exact hz
            obtain ⟨n, t, hp, hpc, hs⟩ := syncTo_sound hprog hv hx (hc1.branch b true hf hbnd)
              (Begin.congr hb hent hp0)
            rw [pstart_congr (q := ps'.branch b true ec) hent] at hp
            exact ⟨n, t, hp, by simp only [Lands]; exact ⟨hpc, hs⟩⟩
          · have hstep : evalG a (L.space a.m) (.breakIf cnd) env w g = (env, w, .cont, g) := by
              simp only [evalG, hz, Bool.false_eq_true, ↓reduceIte]
            rw [evalListG_cons_cont hstep] at hok ⊢
            have hf : nzB (ec.eval c) = false := by rw [hve.1]; simpa [nzB] using hz
            obtain ⟨n, t, hp, hl⟩ := ihw _ rest after _ hr c mem0 init0 env w g
              (hc1.branch (!b) false hf hbnd) (Begin.congr hb hent hp0) hok
            rw [pstart_congr (q := ps'.branch (!b) false ec) hent] at hp
            exact ⟨n, t, hp, hl⟩
        · cases h
      · cases h
    | forLoop cnt it body =>
      simp only [walk] at h
      split at h
      · rename_i x hpc x2 x3 hpr
        split at h
        · rename_i li hli
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hsy, hlo⟩, hwr⟩ := h
          have hci := loop_cnt_ne hlo
          have hstep : evalG a (L.space a.m) (.forLoop cnt it body) env w g =
              ((iterG (stepG (evalG a (L.space a.m) body) it) 0 (env cnt).toNat
                  (X86_64CallLinkSem.updateSlot env it 0#64) w g).1,
               (iterG (stepG (evalG a (L.space a.m) body) it) 0 (env cnt).toNat
                  (X86_64CallLinkSem.updateSlot env it 0#64) w g).2.1, .cont,
               (iterG (stepG (evalG a (L.space a.m) body) it) 0 (env cnt).toNat
                  (X86_64CallLinkSem.updateSlot env it 0#64) w g).2.2) := rfl
          rw [evalListG_cons_cont hstep] at hok ⊢
          have hokl := evalListG_ok a (L.space a.m) rest _ _ _ hok
          have hc1 := hc.set it (e := .lit 0) (v := 0#64) rfl trivial
          obtain ⟨n1, t1, hp1, hpc1, hs1⟩ := syncTo_sound hprog hv hsy hc1 hb
          have henv : (X86_64CallLinkSem.updateSlot env it 0#64) cnt = env cnt := by
            simp only [X86_64CallLinkSem.updateSlot]
            rw [show (cnt == it) = false from by simpa using hci]
            simp only [Bool.false_eq_true, ↓reduceIte]
          have hit0 : (X86_64CallLinkSem.updateSlot env it 0#64) it = BitVec.ofNat 64 0 := by
            simp only [X86_64CallLinkSem.updateSlot, beq_self_eq_true, ↓reduceIte]
          obtain ⟨n2, t2, hp2, hpc2, hs2⟩ := ihl li cnt it body hlo
            ((X86_64CallLinkSem.updateSlot env it 0#64 cnt).toNat - 0) 0 _ w g t1 rfl (Nat.zero_le _)
            hit0 hpc1 hs1 (by rw [henv, Nat.sub_zero]; exact hokl)
          rw [henv, Nat.sub_zero] at hs2
          have hbeg : Begin L codes a (fresh H li.exit li.exitLive) ⟨t2, [], []⟩ := by
            unfold Begin
            simp only [fresh, Bool.false_eq_true, ite_false]
            exact hpc2
          obtain ⟨n3, t3, hp3, hl3⟩ := ihw lc rest after _ hwr ⟨t2, [], []⟩ _ _ _ _ _ (fresh_cons hs2) hbeg hok
          have hp3' : Path L a n3 t2 t3 := hp3
          exact ⟨n1 + (n2 + n3), t3, hp1.cat (hp2.cat hp3'), hl3⟩
        · cases h
      · cases h

theorem walk_loop_sound {L : Layout} {codes : List Code} {H : Hints} {a : Call} {ret : Nat}
    (hprog : program L = codes) (hv : valid L a = true) :
    ∀ fuel, WalkOK L codes H a ret fuel ∧ LoopOK L codes H a ret fuel
  | 0 => ⟨(by intro _ _ _ _ h; cases h), (by intro _ _ _ _ h; cases h)⟩
  | fuel+1 => by
    obtain ⟨ihw, ihl⟩ := walk_loop_sound hprog hv fuel
    exact ⟨walk_step hprog hv ihw ihl, loop_step hprog hv ihw⟩

/-! ### The whole image -/

/-- An image `validate` accepts: from `entry`, a native path returns the
value of the source return slot, restoring the frame. Assumes a source
memory holding the call's header and input, and a source run whose heap
accesses fit the native regions. -/
theorem validate_sound {L : Layout} {codes : List Code} {H : Hints} {src : SWBreakProg} {fuel : Nat}
    (hval : validate L codes H src fuel = true) (hprog : program L = codes)
    {a : Call} (hv : valid L a = true) {mem0 : SMem} (hm : CallMem a mem0)
    (hok : (evalG a (L.space a.m) src.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨mem0⟩ ⟨fun _ => false, true⟩).2.2.2.ok = true) :
    ∃ n u, Path L a n (entry L a) u ∧
      Returned a (evalSWBreakProg src [] (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) mem0).1 u := by
  unfold validate at hval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
  obtain ⟨⟨⟨hl, hpro⟩, hepi⟩, hwalk⟩ := hval
  split at hpro
  · rename_i b0 hb0
    simp only [beq_iff_eq] at hpro
    split at hepi
    · rename_i be ops hbe hops
      simp only [beq_iff_eq] at hepi
      have hfr : L.frame ≤ a.sp.toNat := by
        simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at hv
        omega
      obtain ⟨hpc0, hsv0, hregs0, hscr0⟩ := pro_facts L a b0 hfr hl
      let env0 := X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
      have hrel0 : MemRel a (fun _ => false) mem0 (proState L a b0).scratch := by
        rw [hscr0]
        refine ⟨hm, ?_, ?_⟩
        · intro i b hb
          simp only [entry, Array.getElem?_replicate] at hb
          split at hb <;> cases hb
        · intro i hi
          simp only [entry, Array.size_replicate] at hi
          simp [entry, hi]
      have hcons : Cons L H a entryPS ⟨proState L a b0, [], []⟩ mem0 (fun _ => false) env0 mem0
          (fun _ => false) := by
        refine ⟨hsv0, hrel0, (fun k hk => by cases hk), rfl, ?_, (fun i q hq => by cases hq),
          ⟨rfl, (fun i p q hp => by cases hp), rfl, (fun i p q hp => by cases hp)⟩, rfl, rfl,
          (fun q hq => by cases hq), (fun p hp => by cases hp)⟩
        intro k e hk
        rcases k with _ | _ | _ | _ | k
        · simp [entryPS, lookup] at hk
          subst hk
          exact ⟨hregs0 .rdi (by decide) (by decide), trivial⟩
        · simp [entryPS, lookup] at hk
          subst hk
          exact ⟨hregs0 .rsi (by decide) (by decide), trivial⟩
        · simp [entryPS, lookup] at hk
          subst hk
          exact ⟨hregs0 .rdx (by decide) (by decide), trivial⟩
        · simp [entryPS, lookup] at hk
          subst hk
          exact ⟨hregs0 .rcx (by decide) (by decide), trivial⟩
        · simp [entryPS, lookup] at hk
      have hbeg : Begin L codes a entryPS ⟨proState L a b0, [], []⟩ := by
        unfold Begin
        simp only [entryPS, ite_true]
        exact ⟨b0, hb0, hpro, rfl⟩
      have hokl : (evalListG a (L.space a.m) [src.body] env0 ⟨mem0⟩ ⟨fun _ => false, true⟩).2.2.2.ok =
          true := by
        rw [evalListG_single]; exact hok
      obtain ⟨n, t, hp, hl3⟩ := (walk_loop_sound (ret := src.retSlot) hprog hv fuel).1 none [src.body]
        .done entryPS hwalk ⟨proState L a b0, [], []⟩ mem0 (fun _ => false) env0 ⟨mem0⟩
        ⟨fun _ => false, true⟩ hcons hbeg hokl
      rw [evalListG_single] at hl3
      rcases hres : evalG a (L.space a.m) src.body env0 ⟨mem0⟩ ⟨fun _ => false, true⟩ with
        ⟨e1, w1, c1, g1⟩
      rw [hres] at hl3
      cases c1 with
      | brk => simp [Lands] at hl3
      | cont =>
        simp only [Lands] at hl3
        obtain ⟨htpc, hsim⟩ := hl3
        have hret : (evalSWBreakProg src [] (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
            mem0).1 = e1 src.retSlot := by
          have := evalG_agree a (L.space a.m) src.body env0 ⟨mem0⟩ ⟨fun _ => false, true⟩
          rw [hres] at this
          simp only [evalSWBreakProg]
          rw [this]
        rw [hret]
        have hh := hsim.slots src.retSlot (List.mem_singleton_self _)
        have hdone := epi_ops L a H src.retSlot ops (e1 src.retSlot) t be.nextPC hops hl hfr hsim.saved hh
        have hat : atPC L t.pc = some be := by rw [atPC, hprog, htpc]; exact hbe
        have htick : tick L a t.pc t = shrink L (evalCode L a be t) t.pc := by rw [tick, hat]
        have hev : evalCode L a be t = ops.foldl (step L a) {t with pc := be.nextPC} := by
          rw [evalCode, hepi]
        have hu : Returned a (e1 src.retSlot) (tick L a t.pc t) := by
          rw [htick, shrink, hev]
          split
          · obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := hdone
            have hr := (compact_preserves L (ops.foldl (step L a) {t with pc := be.nextPC}) 0 rfl
              (Nat.zero_le _)).1
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [compact_ok]; exact o1
            · rw [compact_returned]; exact o2
            all_goals rw [hr]; assumption
          · exact hdone
        have adv : advance L a t = some (tick L a t.pc t) := by
          show (if t.ok && t.returned.isNone && (tick L a t.pc t).ok then some (tick L a t.pc t) else none) = _
          rw [hsim.saved.ok, hsim.saved.live, hu.ok]
          rfl
        exact ⟨n + 1, _, hp.cat (Path.step adv), hu⟩
    · simp at hepi
  · simp at hpro

/-- The same as a machine run: every fuel from some bound on returns. -/
theorem validate_run {L : Layout} {codes : List Code} {H : Hints} {src : SWBreakProg} {fuel : Nat}
    (hval : validate L codes H src fuel = true) (hprog : program L = codes)
    {a : Call} (hv : valid L a = true) {mem0 : SMem} (hm : CallMem a mem0)
    (hok : (evalG a (L.space a.m) src.body
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨mem0⟩ ⟨fun _ => false, true⟩).2.2.2.ok = true) :
    ∃ N u, (∀ f, N ≤ f → runMachine L a f (entry L a) = some u) ∧
      Returned a (evalSWBreakProg src [] (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) mem0).1 u := by
  obtain ⟨n, u, hp, hu⟩ := validate_sound hval hprog hv hm hok
  refine ⟨n, u, fun f hf => path_run hp (run_done (by rw [hu.ret]; rfl) 0) (by omega), hu⟩

end NobleByteLev.Native.Refine
