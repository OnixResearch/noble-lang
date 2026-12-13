import NobleNativeRefineMem

/-!
Paths of `NobleNativeRefine.validate`: the relation at sync points, the
invariant along a path, and soundness of the native run that ends a path.
-/
set_option autoImplicit false
namespace NobleByteLev.Native.Refine
open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleByteLev.Native NobleByteLev.Native.Sym
open X86_64CallLinkSem (readLoadWidth LoadWidth)
open X86_64StoreWorldSem (writeStoreWidth StoreWidth)

abbrev SEnv := X86_64CallLinkSem.SlotEnv

/-! ### The relation at sync points -/

/-- The frame the prologue sets up, kept until the epilogue. -/
structure Saved (L : Layout) (a : Call) (s : Cpu) : Prop where
  ok : s.ok = true
  live : s.returned = none
  sp : s.r .rsp = a.sp - w L.frame
  bp : s.r .rbp = a.sp - 48
  bx : s.stack 8 = some (a.regs .rbx)
  r12 : s.stack 16 = some (a.regs .r12)
  r13 : s.stack 24 = some (a.regs .r13)
  r14 : s.stack 32 = some (a.regs .r14)
  r15 : s.stack 40 = some (a.regs .r15)
  rbp : s.stack 48 = some (a.regs .rbp)
  size : s.scratch.size = L.space a.m

/-- Slot `k` holds `v` at its reported location. -/
def Holds (L : Layout) (H : Hints) (s : Cpu) (k : Nat) (v : W) : Prop :=
  match H.loc k with
  | .reg r => s.r r = v
  | .stack d => frameOK L d = true ∧ s.stack (48+d) = some v
  | .const c => v = c
  | .none => False
  | .dead => False

/-- At a sync point: the frame, the live slots in their locations, and the
written scratch bytes. -/
structure Sim (L : Layout) (H : Hints) (a : Call) (live : List Nat) (env : SEnv) (mem : SMem)
    (init : Nat → Bool) (s : Cpu) : Prop where
  saved : Saved L a s
  slots : ∀ k ∈ live, Holds L H s k (env k)
  mem : MemRel a init mem s.scratch

/-! ### Value indices -/

/-- Every load value an expression reads has index below `n`. -/
def ebnd (n : Nat) : E → Prop
  | .val i => i < n
  | .alu _ x y => ebnd n x ∧ ebnd n y
  | .mul x y => ebnd n x ∧ ebnd n y
  | .shiftv _ x y => ebnd n x ∧ ebnd n y
  | .setsub _ x y d => ebnd n x ∧ ebnd n y ∧ ebnd n d
  | .settest _ x d => ebnd n x ∧ ebnd n d
  | .shift _ x _ => ebnd n x
  | .low8 x => ebnd n x
  | .zext32 x => ebnd n x
  | .reg _ => True
  | .slot _ => True
  | .lit _ => True

theorem ebnd_mono {n m : Nat} (h : n ≤ m) (e : E) : ebnd n e → ebnd m e := by
  induction e with
  | val i => exact fun hb => Nat.lt_of_lt_of_le hb h
  | alu _ x y ihx ihy => exact fun hb => ⟨ihx hb.1, ihy hb.2⟩
  | mul x y ihx ihy => exact fun hb => ⟨ihx hb.1, ihy hb.2⟩
  | shiftv _ x y ihx ihy => exact fun hb => ⟨ihx hb.1, ihy hb.2⟩
  | setsub _ x y d ihx ihy ihd => exact fun hb => ⟨ihx hb.1, ihy hb.2.1, ihd hb.2.2⟩
  | settest _ x d ihx ihd => exact fun hb => ⟨ihx hb.1, ihd hb.2⟩
  | shift _ x _ ih => exact ih
  | low8 x ih => exact ih
  | zext32 x ih => exact ih
  | reg _ => exact fun _ => trivial
  | slot _ => exact fun _ => trivial
  | lit _ => exact fun _ => trivial

/-- Extending the load values keeps the value of bounded expressions. -/
theorem eval_ext {n : Nat} (c : Ctx) (xs : List W) (hn : n ≤ c.vals.length) (e : E) :
    ebnd n e → e.eval {c with vals := c.vals ++ xs} = e.eval c := by
  induction e with
  | val i =>
    intro hb
    show (c.vals ++ xs).getD i 0 = c.vals.getD i 0
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (Nat.lt_of_lt_of_le hb hn)]
  | alu op x y ihx ihy =>
    intro hb; show evalAluOp op _ _ = evalAluOp op _ _; rw [ihx hb.1, ihy hb.2]
  | mul x y ihx ihy => intro hb; show _ * _ = _ * _; rw [ihx hb.1, ihy hb.2]
  | shiftv op x y ihx ihy =>
    intro hb; show evalShiftOp op _ _ = evalShiftOp op _ _; rw [ihx hb.1, ihy hb.2]
  | setsub cc x y d ihx ihy ihd =>
    intro hb; simp only [E.eval]; rw [ihx hb.1, ihy hb.2.1, ihd hb.2.2]
  | settest cc x d ihx ihd => intro hb; simp only [E.eval]; rw [ihx hb.1, ihd hb.2]
  | shift op x k ih => intro hb; show evalShiftOp op _ _ = evalShiftOp op _ _; rw [ih hb]
  | low8 x ih => intro hb; show _ &&& _ = _ &&& _; rw [ih hb]
  | zext32 x ih => intro hb; simp only [E.eval]; rw [ih hb]
  | reg _ => intro _; rfl
  | slot _ => intro _; rfl
  | lit _ => intro _; rfl

/-- Write offsets do not change values. -/
theorem eval_offs (c : Ctx) (o : List Nat) (e : E) : e.eval {c with offs := o} = e.eval c := by
  induction e with
  | alu op x y ihx ihy => show evalAluOp op _ _ = evalAluOp op _ _; rw [ihx, ihy]
  | mul x y ihx ihy => show _ * _ = _ * _; rw [ihx, ihy]
  | shiftv op x y ihx ihy => show evalShiftOp op _ _ = evalShiftOp op _ _; rw [ihx, ihy]
  | setsub cc x y d ihx ihy ihd => simp only [E.eval]; rw [ihx, ihy, ihd]
  | settest cc x d ihx ihd => simp only [E.eval]; rw [ihx, ihd]
  | shift op x k ih => show evalShiftOp op _ _ = evalShiftOp op _ _; rw [ih]
  | low8 x ih => show _ &&& _ = _ &&& _; rw [ih]
  | zext32 x ih => simp only [E.eval]; rw [ih]
  | val _ => rfl
  | reg _ => rfl
  | slot _ => rfl
  | lit _ => rfl

theorem srcOp_bnd {n : Nat} (op : X86_64CallLinkSem.ScalarBinOp) {x y : E} (hx : ebnd n x)
    (hy : ebnd n y) : ebnd n (srcOp op x y) := by
  cases op <;> simp only [srcOp, ebnd] <;> first | exact ⟨hx, hy, trivial⟩ | exact ⟨hx, hy⟩

/-! ### Effects along a path -/

def widthOfStore : Nat → StoreWidth
  | 1 => .u8
  | _ => .u64

theorem sw_widthOfStore {n : Nat} (h : n = 1 ∨ n = 8) : sw (widthOfStore n) = some n := by
  rcases h with rfl | rfl <;> rfl

/-- The path's stores applied to the source memory at its start. -/
def applySt (c : Ctx) : List (E × Nat × E) → SMem → SMem
  | [], m => m
  | (ad, n, v) :: rest, m => applySt c rest (writeStoreWidth m (ad.eval c) (widthOfStore n) (v.eval c))

/-- The scratch bytes written after the path's stores. -/
def initSt (a : Call) (c : Ctx) : List (E × Nat × E) → (Nat → Bool) → (Nat → Bool)
  | [], i => i
  | (ad, n, _) :: rest, i => initSt a c rest fun j => i j ||
      ((ad.eval c).toNat - (a.ctx.toNat + 16) ≤ j && j < (ad.eval c).toNat - (a.ctx.toNat + 16) + n)

/-- The path's stores applied to native scratch. -/
def applyNat (a : Call) (c : Ctx) : List (E × Nat × E) → Buf → Buf
  | [], b => b
  | (ad, n, v) :: rest, b =>
    applyNat a c rest (writeBytes ((ad.eval c).toNat - (a.ctx.toNat + 16)) (v.eval c) n b)

theorem applySt_snoc (c : Ctx) (q : E × Nat × E) : ∀ (l : List (E × Nat × E)) (m : SMem),
    applySt c (l ++ [q]) m =
      writeStoreWidth (applySt c l m) (q.1.eval c) (widthOfStore q.2.1) (q.2.2.eval c)
  | [], _ => rfl
  | _ :: rest, _ => applySt_snoc c q rest _

theorem initSt_snoc (a : Call) (c : Ctx) (q : E × Nat × E) : ∀ (l : List (E × Nat × E)) (i : Nat → Bool),
    initSt a c (l ++ [q]) i = fun j => initSt a c l i j ||
      ((q.1.eval c).toNat - (a.ctx.toNat + 16) ≤ j && j < (q.1.eval c).toNat - (a.ctx.toNat + 16) + q.2.1)
  | [], _ => rfl
  | _ :: rest, _ => initSt_snoc a c q rest _

theorem applySt_ext (c : Ctx) (xs : List W) (n : Nat) (hn : n ≤ c.vals.length) :
    ∀ (l : List (E × Nat × E)) (m : SMem), (∀ q ∈ l, ebnd n q.1 ∧ ebnd n q.2.2) →
      applySt {c with vals := c.vals ++ xs} l m = applySt c l m
  | [], _, _ => rfl
  | (ad, k, v) :: rest, m, h => by
    have h0 := h (ad, k, v) (List.mem_cons_self ..)
    simp only [applySt]
    rw [eval_ext c xs hn ad h0.1, eval_ext c xs hn v h0.2]
    exact applySt_ext c xs n hn rest _ fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem initSt_ext (a : Call) (c : Ctx) (xs : List W) (n : Nat) (hn : n ≤ c.vals.length) :
    ∀ (l : List (E × Nat × E)) (i : Nat → Bool), (∀ q ∈ l, ebnd n q.1) →
      initSt a {c with vals := c.vals ++ xs} l i = initSt a c l i
  | [], _, _ => rfl
  | (ad, k, v) :: rest, i, h => by
    simp only [initSt]
    rw [eval_ext c xs hn ad (h (ad, k, v) (List.mem_cons_self ..))]
    exact initSt_ext a c xs n hn rest _ fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- Source stores and their native writes keep the memory relation. -/
theorem applySt_rel {L : Layout} {a : Call} (hv : valid L a = true) (c : Ctx) :
    ∀ (l : List (E × Nat × E)) (init : Nat → Bool) (mem : SMem) (scr : Buf),
      scr.size = L.space a.m → MemRel a init mem scr →
      (∀ q ∈ l, storeFits a (L.space a.m) (q.1.eval c) q.2.1 = true ∧ (q.2.1 = 1 ∨ q.2.1 = 8)) →
      MemRel a (initSt a c l init) (applySt c l mem) (applyNat a c l scr)
  | [], _, _, _, _, hm, _ => hm
  | (ad, n, v) :: rest, init, mem, scr, hsz, hm, hq => by
    have h0 := hq (ad, n, v) (List.mem_cons_self ..)
    have hm' := MemRel.store hv hsz hm (sw_widthOfStore h0.2) h0.1 (v.eval c)
    exact applySt_rel hv c rest _ _ _ (by rw [writeBytes_size, hsz]) hm'
      fun q hq' => hq q (List.mem_cons_of_mem _ hq')

/-! ### Seeds -/

/-- The native address forms of the path's accesses, position for position. -/
structure SeedOK (ps : PS) : Prop where
  lenL : ps.seedL.length = ps.loads.length
  load : ∀ (i : Nat) (p q : E × Nat), ps.seedL[i]? = some p → ps.loads[i]? = some q →
    norm p.1 = norm q.1 ∧ p.2 = q.2
  lenS : ps.seedS.length = ps.stores.length
  store : ∀ (i : Nat) (p : E × Nat) (q : E × Nat × E), ps.seedS[i]? = some p → ps.stores[i]? = some q →
    norm p.1 = norm q.1 ∧ p.2 = q.2.1

theorem SeedOK.congr {p q : PS} (h : SeedOK q) (h1 : p.seedL = q.seedL) (h2 : p.seedS = q.seedS)
    (h3 : p.loads = q.loads) (h4 : p.stores = q.stores) : SeedOK p := by
  obtain ⟨l1, l2, l3, l4⟩ := h
  exact ⟨by rw [h1, h3]; exact l1, by rw [h1, h3]; exact l2, by rw [h2, h4]; exact l3,
    by rw [h2, h4]; exact l4⟩

theorem findLoad_spec {x : E} {n : Nat} : ∀ {l : List (E × Nat)} {i : Nat}, findLoad x n l = some i →
    ∃ q, l[i]? = some q ∧ norm q.1 = norm x ∧ q.2 = n
  | [], _, h => by simp [findLoad] at h
  | (b, m) :: rest, i, h => by
    simp only [findLoad] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨(b, m), rfl, hc.1, hc.2⟩
    · cases hr : findLoad x n rest with
      | none => rw [hr] at h; cases h
      | some j =>
        rw [hr] at h; cases h
        obtain ⟨q, hq, h1, h2⟩ := findLoad_spec hr
        exact ⟨q, by simpa using hq, h1, h2⟩

theorem set_get_cases {α : Type} (l : List α) (i j : Nat) (x y : α) (h : (l.set i x)[j]? = some y) :
    (i = j ∧ y = x) ∨ (i ≠ j ∧ l[j]? = some y) := by
  by_cases hij : i = j
  · subst hij
    rw [List.getElem?_set] at h
    by_cases hl : i < l.length
    · simp only [hl, ↓reduceIte, Option.some.injEq] at h
      exact Or.inl ⟨rfl, h.symm⟩
    · simp only [hl, ↓reduceIte] at h
      cases h
  · exact Or.inr ⟨hij, by rwa [List.getElem?_set_ne hij] at h⟩

theorem reseed_spec {ps ps' : PS} {f : Fail} (h : reseed ps f = some ps') (hs : SeedOK ps) :
    SeedOK ps' ∧ ps' = {ps with seedL := ps'.seedL, seedS := ps'.seedS} := by
  cases f with
  | load _ e n =>
    simp only [reseed] at h
    split at h
    · rename_i i hi
      split at h
      · cases h
      · cases h
        obtain ⟨q, hq, h1, h2⟩ := findLoad_spec hi
        refine ⟨⟨by rw [List.length_set]; exact hs.lenL, ?_, hs.lenS, hs.store⟩, rfl⟩
        intro j p q' hp hq'
        rcases set_get_cases _ _ _ _ _ hp with ⟨rfl, rfl⟩ | ⟨_, hp'⟩
        · rw [hq] at hq'; cases hq'; exact ⟨h1.symm, h2.symm⟩
        · exact hs.load j p q' hp' hq'
    · cases h
  | store _ e n =>
    simp only [reseed] at h
    split at h
    · rename_i i hi
      split at h
      · cases h
      · cases h
        obtain ⟨q, hq, h1, h2⟩ := findLoad_spec hi
        refine ⟨⟨hs.lenL, hs.load, by rw [List.length_set]; exact hs.lenS, ?_⟩, rfl⟩
        intro j p q' hp hq'
        rcases set_get_cases _ _ _ _ _ hp with ⟨rfl, rfl⟩ | ⟨_, hp'⟩
        · rw [List.getElem?_map, hq'] at hq; cases hq; exact ⟨h1.symm, h2.symm⟩
        · exact hs.store j p q' hp' hq'
    · cases h
  | code _ => cases h
  | inst _ => cases h
  | frame _ => cases h
  | slot _ _ => cases h
  | _ => cases h

theorem discover_spec {α : Type} {k : PS → Except Fail α} :
    ∀ (fuel : Nat) (ps q : PS) (x : α), discover k fuel ps = some (q, x) → SeedOK ps →
      k q = .ok x ∧ SeedOK q ∧ q = {ps with seedL := q.seedL, seedS := q.seedS}
  | 0, _, _, _, h, _ => by cases h
  | fuel+1, ps, q, x, h, hs => by
    simp only [discover] at h
    split at h
    · rename_i y hy
      cases h
      exact ⟨hy, hs, rfl⟩
    · rename_i f _
      cases hr : reseed ps f with
      | none => rw [hr] at h; cases h
      | some ps1 =>
        rw [hr] at h
        obtain ⟨hs1, e1⟩ := reseed_spec hr hs
        obtain ⟨hk, hsq, eq⟩ := discover_spec fuel ps1 q x h hs1
        refine ⟨hk, hsq, ?_⟩
        rw [eq, e1]

/-! ### Runs -/

theorem runTo_spec {L : Layout} {codes : List Code} {ps : PS} {target : Nat} :
    ∀ (fuel n : Nat) (S S' : St) (m : Nat), (ps.entry = false ∨ 0 < n) →
      runTo L codes ps target fuel n S = .ok (m, S') →
      ∃ k, symRun L codes ps.known ps.seedL ps.seedS k S = .ok S' ∧ m = n + k ∧ S'.pc = target ∧
        S'.dec = []
  | 0, _, _, _, _, _, h => by cases h
  | fuel+1, n, S, S', m, hn, h => by
    simp only [runTo] at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hc
      exact ⟨0, rfl, rfl, hc.1.2, hc.1.1⟩
    · have hr : (if n == 0 then first L codes ps S else symFrag L codes ps.known ps.seedL ps.seedS S) =
          symFrag L codes ps.known ps.seedL ps.seedS S := by
        rcases hn with he | hn
        · simp [first, he]
        · simp [show n ≠ 0 by omega]
      rw [hr] at h
      split at h
      · rename_i S1 h1
        obtain ⟨k, hk, hm, hpc, hdec⟩ := runTo_spec fuel (n+1) S1 S' m (Or.inr (by omega)) h
        refine ⟨k+1, ?_, by omega, hpc, hdec⟩
        simp only [symRun, h1]
        exact hk
      · cases h

theorem runTo_entry {L : Layout} {codes : List Code} {ps : PS} {target fuel : Nat} {S S' : St} {m : Nat}
    (he : ps.entry = true) (h : runTo L codes ps target fuel 0 S = .ok (m, S')) :
    ∃ b S1 k, codes.find? (fun b => b.pc == 0) = some b ∧
      symOps L ps.known ps.seedL ps.seedS 0 {S with pc := b.nextPC} (b.ops.drop 8) = .ok S1 ∧
      symRun L codes ps.known ps.seedL ps.seedS k S1 = .ok S' ∧ m = 1 + k ∧ S'.pc = target ∧
      S'.dec = [] := by
  cases fuel with
  | zero => cases h
  | succ fuel =>
    simp only [runTo, he, Bool.true_and, beq_self_eq_true, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false, ite_true, first] at h
    split at h
    · rename_i S1 hS1
      split at hS1
      · cases hS1
      · rename_i b hb
        obtain ⟨k, hk, hm, hpc, hdec⟩ := runTo_spec fuel 1 S1 S' m (Or.inr (by omega)) h
        exact ⟨b, S1, k, hb, hS1, hk, hm, hpc, hdec⟩
    · cases h

theorem probe_spec {L : Layout} {codes : List Code} {ps ps' : PS} {here : Nat} {cc : CondCode} {f : F}
    (h : probe L codes ps = some (ps', here, cc, f)) (hs : SeedOK ps) :
    SeedOK ps' ∧ ps' = {ps with seedL := ps'.seedL, seedS := ps'.seedS} := by
  simp only [probe] at h
  split at h
  · rename_i q here' S hq
    split at h
    · cases h
      obtain ⟨_, hsq, eq⟩ := discover_spec _ _ q _ hq (SeedOK.congr hs rfl rfl rfl rfl)
      refine ⟨SeedOK.congr hsq rfl rfl ?_ ?_, rfl⟩
      · rw [eq]
      · rw [eq]
    · cases h
  · cases h

/-! ### Prologue and epilogue -/

/-- One push of the prologue. -/
theorem push_eq (L : Layout) (a : Call) (s : Cpu) (r : Gpr) (k : Nat) (hk : k < 6)
    (hsp : s.r .rsp = a.sp - w (8*k)) (hle : 48 ≤ a.sp.toNat) :
    step L a s (.reg (.pushReg r)) =
      {s with r := updateReg s.r .rsp (a.sp - w (8*(k+1))),
              stack := fun i => if i == 8*(k+1) then some (s.r r) else s.stack i} := by
  have e1 : s.r .rsp - 8 = a.sp - w (8*(k+1)) := by
    rw [hsp]; simp only [w]; bv_omega
  have e2 : a.sp.toNat - (a.sp - w (8*(k+1))).toNat = 8*(k+1) := by
    simp only [w]; bv_omega
  have hc : (8 ≤ 8*(k+1) && 8*(k+1) ≤ 48 && 8*(k+1) % 8 == 0) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
  simp only [step, regOp, put, save, requireB, e1, e2, hc, Bool.and_true]

theorem signExtend_locals {n : Nat} (h : n < 2^31) : (BitVec.ofNat 32 n).signExtend 64 = w n := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, w]
    omega
  · rw [BitVec.msb_eq_false_iff_two_mul_lt]
    simp only [BitVec.toNat_ofNat]
    omega

/-- The state after the prologue instructions of fragment `b`. -/
def proState (L : Layout) (a : Call) (b : Code) : Cpu :=
  (proOps L.locals).foldl (step L a) {entry L a with pc := b.nextPC}

theorem pro_facts (L : Layout) (a : Call) (b : Code) (hle : L.frame ≤ a.sp.toNat) (hl : L.locals < 2^31) :
    let s := proState L a b
    s.pc = b.nextPC ∧ Saved L a s ∧ (∀ r, r ≠ .rsp → r ≠ .rbp → s.r r = a.regs r) ∧
      s.scratch = (entry L a).scratch := by
  intro s
  have h48 : 48 ≤ a.sp.toNat := by unfold Layout.frame at hle; omega
  simp only [s, proState, proOps, List.foldl]
  rw [push_eq L a _ .rbx 0 (by decide) ?h0 h48, push_eq L a _ .r12 1 (by decide) ?h1 h48,
    push_eq L a _ .r13 2 (by decide) ?h2 h48, push_eq L a _ .r14 3 (by decide) ?h3 h48,
    push_eq L a _ .r15 4 (by decide) ?h4 h48, push_eq L a _ .rbp 5 (by decide) ?h5 h48]
  case h0 => simp [entry, Call.sp, w]
  case h1 => simp
  case h2 => simp
  case h3 => simp
  case h4 => simp
  case h5 => simp
  have hsub : a.sp - w 48 - w L.locals = a.sp - w L.frame := by
    unfold Layout.frame; simp only [w]; bv_omega
  refine ⟨rfl, ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, rfl⟩
  all_goals simp [step, regOp, arith, put, evalAluOp, updateReg, signExtend_locals hl, hsub, entry, w]
  intro r h1 h2
  simp [h1, h2]


/-- One pop of the epilogue. -/
theorem pop_eq (L : Layout) (a : Call) (s : Cpu) (r : Gpr) (k : Nat) (v : W) (hk : 1 ≤ k ∧ k ≤ 6)
    (hsp : s.r .rsp = a.sp - w (8*k)) (hle : 48 ≤ a.sp.toNat) (hv : s.stack (8*k) = some v) :
    step L a s (.reg (.popReg r)) =
      {s with r := updateReg (updateReg s.r .rsp (a.sp - w (8*(k-1)))) r v} := by
  have e1 : s.r .rsp + 8 = a.sp - w (8*(k-1)) := by
    rw [hsp]; simp only [w]; bv_omega
  have e2 : a.sp.toNat - (s.r .rsp).toNat = 8*k := by
    rw [hsp]; simp only [w]; bv_omega
  have hc : (8 ≤ 8*k && 8*k ≤ 48 && 8*k % 8 == 0) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
  simp only [step, regOp, put, requireB, e1, e2, hv, hc, Option.getD_some, Option.isSome_some,
    Bool.and_true]

/-- After the epilogue: returned with the frame restored and `v` in `rax`. -/
structure Returned (a : Call) (v : W) (u : Cpu) : Prop where
  ok : u.ok = true
  ret : u.returned = some (readMem64Le a.stackMem0 a.sp)
  rax : u.r .rax = v
  rsp : u.r .rsp = a.sp + 8
  rbx : u.r .rbx = a.regs .rbx
  rbp : u.r .rbp = a.regs .rbp
  r12 : u.r .r12 = a.regs .r12
  r13 : u.r .r13 = a.regs .r13
  r14 : u.r .r14 = a.regs .r14
  r15 : u.r .r15 = a.regs .r15

theorem epi_ops (L : Layout) (a : Call) (H : Hints) (ret : Nat) (ops : List Inst) (v : W) (t : Cpu) (p : Nat)
    (hops : epiOps L.locals (H.loc ret) = some ops) (hl : L.locals < 2^31) (hle : L.frame ≤ a.sp.toNat)
    (hs : Saved L a t) (hh : Holds L H t ret v) :
    Returned a v (ops.foldl (step L a) {t with pc := p}) := by
  have h48 : 48 ≤ a.sp.toNat := by unfold Layout.frame at hle; omega
  have hsx := signExtend_locals hl
  have hfr : a.sp - w L.frame + w L.locals = a.sp - w (8*6) := by
    unfold Layout.frame; simp only [w]; bv_omega
  unfold Holds at hh
  unfold epiOps at hops
  split at hops
  · rename_i d heq
    rw [heq] at hh
    cases hops
    obtain ⟨hf, hsd⟩ := hh
    simp only [frameOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
    have hd' : d % 18446744073709551616 = d := Nat.mod_eq_of_lt (by omega)
    simp only [List.foldl]
    rw [pop_eq L a _ .rbp 6 (a.regs .rbp) (by decide) ?a6 h48 ?b6,
      pop_eq L a _ .r15 5 (a.regs .r15) (by decide) ?a5 h48 ?b5,
      pop_eq L a _ .r14 4 (a.regs .r14) (by decide) ?a4 h48 ?b4,
      pop_eq L a _ .r13 3 (a.regs .r13) (by decide) ?a3 h48 ?b3,
      pop_eq L a _ .r12 2 (a.regs .r12) (by decide) ?a2 h48 ?b2,
      pop_eq L a _ .rbx 1 (a.regs .rbx) (by decide) ?a1 h48 ?b1]
    · constructor <;> simp [step, regOp, arith, put, readSlot, requireB, inFrame, Cpu.slot, evalAluOp,
        hsx, hd', hf, hsd, hs.ok, hs.sp, hs.bp, updateReg, w, hfr]
    all_goals simp [step, regOp, arith, put, readSlot, requireB, inFrame, Cpu.slot, evalAluOp, hsx,
      hd', hf, hsd, hs.ok, hs.sp, hs.bp, hs.rbp, hs.r15, hs.r14, hs.r13, hs.r12, hs.bx, updateReg, w, hfr]
  · rename_i r heq
    rw [heq] at hh
    cases hops
    simp only [List.foldl]
    rw [pop_eq L a _ .rbp 6 (a.regs .rbp) (by decide) ?c6 h48 ?e6,
      pop_eq L a _ .r15 5 (a.regs .r15) (by decide) ?c5 h48 ?e5,
      pop_eq L a _ .r14 4 (a.regs .r14) (by decide) ?c4 h48 ?e4,
      pop_eq L a _ .r13 3 (a.regs .r13) (by decide) ?c3 h48 ?e3,
      pop_eq L a _ .r12 2 (a.regs .r12) (by decide) ?c2 h48 ?e2,
      pop_eq L a _ .rbx 1 (a.regs .rbx) (by decide) ?c1 h48 ?e1]
    · constructor <;> simp [step, regOp, arith, put, evalAluOp, hsx, hh, hs.ok, hs.sp, updateReg, w, hfr]
    all_goals simp [step, regOp, arith, put, evalAluOp, hsx, hh, hs.ok, hs.sp, hs.rbp, hs.r15,
      hs.r14, hs.r13, hs.r12, hs.bx, updateReg, w, hfr]
  · cases hops

/-! ### The invariant along a path -/

/-- `ps` describes the concrete path from `c.s`, where the source memory is
`mem0` and `init0` marks the written scratch bytes, to the source state
`env`, `mem`, `init`. -/
structure Cons (L : Layout) (H : Hints) (a : Call) (ps : PS) (c : Ctx) (mem0 : SMem)
    (init0 : Nat → Bool) (env : SEnv) (mem : SMem) (init : Nat → Bool) : Prop where
  saved : Saved L a c.s
  rel0 : MemRel a init0 mem0 c.s.scratch
  known : ∀ k ∈ ps.known, (c.s.stack k).isSome = true
  vlen : c.vals.length = ps.loads.length
  vals : ∀ k e, lookup k ps.env = some e → e.eval c = env k ∧ ebnd ps.loads.length e
  loads : ∀ (i : Nat) (q : E × Nat), ps.loads[i]? = some q →
    ebnd i q.1 ∧ loadAt a c.s (q.1.eval c) q.2 = some (c.vals.getD i 0)
  seeds : SeedOK ps
  stores : mem = applySt c ps.stores mem0
  ghost : init = initSt a c ps.stores init0
  stB : ∀ q ∈ ps.stores, ebnd ps.loads.length q.1 ∧ ebnd ps.loads.length q.2.2 ∧
    storeFits a (L.space a.m) (q.1.eval c) q.2.1 = true ∧ (q.2.1 = 1 ∨ q.2.1 = 8)
  facts : ∀ p ∈ ps.facts, nzB (p.1.eval c) = p.2 ∧ ebnd ps.loads.length p.1

/-- Where a path starts: inside fragment 0 after the prologue, or at its sync point. -/
def Begin (L : Layout) (codes : List Code) (a : Call) (ps : PS) (c : Ctx) : Prop :=
  if ps.entry then ∃ b, codes.find? (fun b => b.pc == 0) = some b ∧
    b.ops.take 8 = proOps L.locals ∧ c.s = proState L a b
  else c.s.pc = ps.pc0

/-- The machine state the native path starts from. -/
def pstart (L : Layout) (a : Call) (ps : PS) (c : Ctx) : Cpu := if ps.entry then entry L a else c.s

def offsOf (a : Call) (c : Ctx) (seeds : List (E × Nat)) : List Nat :=
  seeds.map fun p => (p.1.eval c).toNat - (a.ctx.toNat + 16)

/-- The executor's context for a path: its store offsets. -/
def runCtx (a : Call) (ps : PS) (c : Ctx) : Ctx := {c with offs := offsOf a c ps.seedS}

theorem Cons.reseed {L : Layout} {H : Hints} {a : Call} {ps q : PS} {c : Ctx} {mem0 mem : SMem}
    {init0 init : Nat → Bool} {env : SEnv} (hc : Cons L H a ps c mem0 init0 env mem init)
    (hs : SeedOK q) (eq : q = {ps with seedL := q.seedL, seedS := q.seedS}) :
    Cons L H a q c mem0 init0 env mem init := by
  obtain ⟨sv, m0, kn, vl, vs, ld, _, st, gh, sb, fc⟩ := hc
  have e1 : q.known = ps.known := by rw [eq]
  have e2 : q.loads = ps.loads := by rw [eq]
  have e3 : q.env = ps.env := by rw [eq]
  have e4 : q.stores = ps.stores := by rw [eq]
  have e5 : q.facts = ps.facts := by rw [eq]
  exact ⟨sv, m0, by rw [e1]; exact kn, by rw [e2]; exact vl, by rw [e3, e2]; exact vs,
    by rw [e2]; exact ld, hs, by rw [e4]; exact st, by rw [e4]; exact gh, by rw [e4, e2]; exact sb,
    by rw [e5, e2]; exact fc⟩

/-- The executor's environment for a path. -/
theorem Cons.env {L : Layout} {H : Hints} {a : Call} {ps : PS} {c : Ctx} {mem0 mem : SMem}
    {init0 init : Nat → Bool} {env : SEnv} (hv : valid L a = true)
    (hc : Cons L H a ps c mem0 init0 env mem init) :
    Env L a (runCtx a ps c) ps.known ps.seedL ps.seedS where
  bp := hc.saved.bp
  sp := hc.saved.sp
  known := hc.known
  load i e n h := by
    have hi : i < ps.loads.length := by
      rw [← hc.seeds.lenL]; exact (List.getElem?_eq_some_iff.mp h).1
    have hq : ps.loads[i]? = some ps.loads[i] := List.getElem?_eq_getElem hi
    obtain ⟨hn, hw⟩ := hc.seeds.load i (e, n) _ h hq
    show loadAt a c.s (e.eval (runCtx a ps c)) n = some (c.vals.getD i 0)
    rw [runCtx, eval_offs, norm_eq_eval hn, show n = ps.loads[i].2 from hw]
    exact (hc.loads i _ hq).2
  store i e n h t v hsz := by
    have hi : i < ps.stores.length := by
      rw [← hc.seeds.lenS]; exact (List.getElem?_eq_some_iff.mp h).1
    have hq : ps.stores[i]? = some ps.stores[i] := List.getElem?_eq_getElem hi
    obtain ⟨hn, hw⟩ := hc.seeds.store i (e, n) _ h hq
    obtain ⟨_, _, hfit, hwid⟩ := hc.stB _ (List.getElem_mem hi)
    have he : e.eval (runCtx a ps c) = ps.stores[i].1.eval c := by
      rw [runCtx, eval_offs, norm_eq_eval hn]
    have hoff : (runCtx a ps c).offs.getD i 0 = (ps.stores[i].1.eval c).toNat - (a.ctx.toNat + 16) := by
      simp only [runCtx, offsOf, List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some,
        Option.getD_some]
      rw [norm_eq_eval hn]
    have hsz' : t.scratch.size = L.space a.m := by rw [hsz]; exact hc.saved.size
    rw [he, hoff, show n = ps.stores[i].2.1 from hw]
    exact storeAt_src hv hsz' (by omega) hfit v

/-- Native writes that `writesOK` matched to the source stores write the
same bytes. -/
theorem applyWrites_nat (a : Call) (c : Ctx) (seeds : List (E × Nat)) :
    ∀ (ws : List (Nat × E × Nat)) (sts : List (E × Nat × E)) (buf : Buf),
      ws.length = sts.length → (∀ x ∈ ws.zip sts, wrOK seeds x = true) →
      applyWrites {c with offs := offsOf a c seeds} ws buf = applyNat a c sts buf
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _ => by simp at h
  | (i, v, n) :: ws, (ad, n', v') :: sts, buf, hl, ha => by
    have h0 := ha ((i, v, n), (ad, n', v')) (by simp)
    simp only [wrOK, Bool.and_eq_true, beq_iff_eq] at h0
    obtain ⟨⟨hn, hv⟩, hs⟩ := h0
    split at hs
    · rename_i a' _ hseed
      simp only [beq_iff_eq] at hs
      have hoff : (offsOf a c seeds).getD i 0 = (ad.eval c).toNat - (a.ctx.toNat + 16) := by
        simp only [offsOf, List.getD_eq_getElem?_getD, List.getElem?_map, hseed, Option.map_some,
          Option.getD_some]
        rw [norm_eq_eval hs]
      simp only [applyWrites, applyNat]
      rw [hoff, eval_offs c (offsOf a c seeds) v, norm_eq_eval (c := c) hv, hn]
      exact applyWrites_nat a c seeds ws sts _ (by simpa using hl)
        fun x hx => ha x (List.mem_cons_of_mem _ hx)
    · cases hs

/-- A run that writes no stack word at or below the saved registers keeps the frame. -/
theorem Saved.run {L : Layout} {a : Call} {c : Ctx} {S : St} {t : Cpu} (hs : Saved L a c.s)
    (rel : Rel L a c S t) (hstk : ∀ p ∈ S.stack, 48 < p.1) : Saved L a t := by
  have keep : ∀ k, k % 8 = 0 → k ≤ 48 → t.stack k = c.s.stack k := fun k h8 hk =>
    rel.keep k h8 (by unfold Layout.frame; omega) (lookup_none fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
      have := hstk p hp
      omega)
  refine ⟨rel.ok, rel.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rel.regs, show S.regs.get .rsp = S.regs.rsp from rfl, rel.sp]; exact hs.sp
  · rw [rel.regs, show S.regs.get .rbp = S.regs.rbp from rfl, rel.bp]; exact hs.bp
  · rw [keep 8 rfl (by decide)]; exact hs.bx
  · rw [keep 16 rfl (by decide)]; exact hs.r12
  · rw [keep 24 rfl (by decide)]; exact hs.r13
  · rw [keep 32 rfl (by decide)]; exact hs.r14
  · rw [keep 40 rfl (by decide)]; exact hs.r15
  · rw [keep 48 rfl (by decide)]; exact hs.rbp
  · rw [rel.scratch, applyWrites_size]; exact hs.size

/-- A slot `slotOK` accepts is in its location after the run. -/
theorem slotOK_holds {L : Layout} {H : Hints} {a : Call} {ps : PS} {S : St} {c : Ctx} {t : Cpu}
    {env : SEnv} {k : Nat} (h : slotOK L H ps S k = true) (rel : Rel L a c S t)
    (hvals : ∀ k e, lookup k ps.env = some e → e.eval c = env k)
    (hknown : ∀ k ∈ ps.known, (c.s.stack k).isSome = true) : Holds L H t k (env k) := by
  unfold slotOK at h
  unfold Holds
  split at h
  · rename_i r e hloc hval
    rw [hloc]
    dsimp only
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    rw [rel.regs, norm_eq_eval h.2, hvals k e hval]
  · rename_i d e hloc hval
    rw [hloc]
    dsimp only
    simp only [Bool.and_eq_true] at h
    obtain ⟨hf, hs⟩ := h
    refine ⟨hf, ?_⟩
    split at hs
    · rename_i e' hsv
      simp only [beq_iff_eq] at hs
      unfold slotVal at hsv
      split at hsv
      · rename_i v hl
        cases hsv
        rw [rel.slots _ _ hl, norm_eq_eval hs, hvals k e hval]
      · rename_i hl
        split at hsv
        · rename_i hcon
          cases hsv
          simp only [frameOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf
          rw [rel.keep _ (by omega) (by unfold Layout.frame; omega) hl]
          have hsome := hknown _ (List.contains_iff_mem.mp hcon)
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
          rw [hx, ← hvals k e hval, ← norm_eq_eval hs]
          show some x = some ((c.s.stack (48+d)).getD 0)
          rw [hx]; rfl
        · cases hsv
    · cases hs
  · rename_i v e hloc hval
    rw [hloc]
    dsimp only
    simp only [beq_iff_eq] at h
    rw [← hvals k e hval, ← norm_eval c e, h]
    rfl
  · cases h

/-- Obligations matched to true facts hold. -/
theorem obls_hold {c : Ctx} : ∀ (os : List Obl) (fs : List (E × Bool)), os.length = fs.length →
    (∀ x ∈ os.zip fs, oblOK x.1 x.2 = true) → (∀ f ∈ fs, nzB (f.1.eval c) = f.2) →
    ∀ o ∈ os, o.Holds c
  | [], _, _, _, _, _, ho => by cases ho
  | _ :: _, [], hl, _, _, _, _ => by simp at hl
  | o :: os, f :: fs, hl, ha, hf, o', ho' => by
    rcases List.mem_cons.mp ho' with rfl | ho'
    · exact oblOK_sound (e := f.1) (nz := f.2) (ha (o', f) (by simp)) c (hf f (List.mem_cons_self ..))
    · exact obls_hold os fs (by simpa using hl) (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun f' hf' => hf f' (List.mem_cons_of_mem _ hf')) o' ho'

/-- The first fragment after the prologue. -/
theorem entry_step {L : Layout} {a : Call} {c : Ctx} {codes : List Code} {known : List Nat}
    {loads stores : List (E × Nat)} {b : Code} {p : Nat} {dec : List Bool} {S1 : St}
    (env : Env L a c known loads stores) (hprog : program L = codes)
    (hb : codes.find? (fun b => b.pc == 0) = some b) (hpro : b.ops.take 8 = proOps L.locals)
    (hs : c.s = proState L a b) (hpc : c.s.pc = b.nextPC) (hok : c.s.ok = true)
    (hlive : c.s.returned = none)
    (h1 : symOps L known loads stores 0 {start p dec with pc := b.nextPC} (b.ops.drop 8) = .ok S1)
    (hO : ∀ o ∈ S1.obls, o.Holds c) :
    ∃ t, Path L a 1 (entry L a) t ∧ Rel L a c S1 t := by
  have rel0 : Rel L a c {start p dec with pc := b.nextPC} c.s := by
    have := start_rel (L := L) (a := a) (c := c) (dec := dec) hok hlive
    rw [hpc] at this
    exact this
  have re := symOps_sound env (b.ops.drop 8) _ S1 c.s rel0 h1 hO
  have hev : evalCode L a b (entry L a) = (b.ops.drop 8).foldl (step L a) c.s := by
    conv => lhs; rw [evalCode, ← List.take_append_drop 8 b.ops]
    rw [List.foldl_append, hpro, hs]
    rfl
  have hat : atPC L 0 = some b := by rw [atPC, hprog]; exact hb
  have htick : tick L a 0 (entry L a) = shrink L (evalCode L a b (entry L a)) 0 := by
    rw [tick, hat]
  have rel1 : Rel L a c S1 (tick L a 0 (entry L a)) := by
    rw [htick, shrink, hev]
    split
    · exact re.compact
    · exact re
  refine ⟨_, Path.step ?_, rel1⟩
  show (if (entry L a).ok && (entry L a).returned.isNone && (tick L a (entry L a).pc (entry L a)).ok then
    some (tick L a (entry L a).pc (entry L a)) else none) = _
  rw [show (entry L a).pc = 0 from rfl, rel1.ok]
  rfl

theorem pro_pc (L : Layout) (a : Call) (b : Code) : (proState L a b).pc = b.nextPC := by
  simp [proState, proOps, step, regOp, put, save, requireB, arith]

/-- A path that `syncTo` accepts reaches `pc` with `live` in their locations. -/
theorem syncTo_sound {L : Layout} {codes : List Code} {H : Hints} {a : Call}
    (hprog : program L = codes) (hv : valid L a = true)
    {ps : PS} {pc : Nat} {live : List Nat} (h : syncTo L codes H ps pc live = true)
    {c : Ctx} {mem0 mem : SMem} {init0 init : Nat → Bool} {env : SEnv}
    (hc : Cons L H a ps c mem0 init0 env mem init) (hb : Begin L codes a ps c) :
    ∃ n t, Path L a n (pstart L a ps c) t ∧ t.pc = pc ∧ Sim L H a live env mem init t := by
  unfold syncTo at h
  split at h
  · rename_i q m S hdisc
    simp only [writesOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hlen, hobl⟩, hstk⟩, hlive⟩, hwlen, hw⟩ := h
    obtain ⟨hrun, hsq, eq⟩ := discover_spec _ ps q (m, S) hdisc hc.seeds
    have hcq := hc.reseed hsq eq
    have he : q.entry = ps.entry := by rw [eq]
    have hp0 : q.pc0 = ps.pc0 := by rw [eq]
    have envq := hcq.env hv
    have hO : ∀ o ∈ S.obls, o.Holds (runCtx a q c) :=
      obls_hold S.obls q.facts hlen hobl fun f hf => by
        rw [runCtx, eval_offs]; exact (hcq.facts f hf).1
    obtain ⟨n, t, hp, rel, hpc⟩ : ∃ n t, Path L a n (pstart L a ps c) t ∧ Rel L a (runCtx a q c) S t ∧
        S.pc = pc := by
      unfold Begin at hb
      unfold pstart
      cases hent : ps.entry with
      | false =>
        rw [hent] at hb
        simp only [Bool.false_eq_true, ite_false] at hb ⊢
        obtain ⟨k, hk, _, hpc, _⟩ := runTo_spec runFuel 0 q.start S m (Or.inl (he.trans hent)) hrun
        have hst : q.start = start (runCtx a q c).s.pc q.dec := by
          show start q.pc0 q.dec = start c.s.pc q.dec
          rw [hp0, hb]
        rw [hst] at hk
        obtain ⟨t, hp, rel⟩ := run_sound envq hprog hcq.saved.ok hcq.saved.live hk hO
        exact ⟨k, t, hp, rel, hpc⟩
      | true =>
        rw [hent] at hb
        simp only [ite_true] at hb ⊢
        obtain ⟨b, hb0, hpro, hs⟩ := hb
        obtain ⟨b', S1, k, hb', h1, hk, _, hpc, _⟩ := runTo_entry (he.trans hent) hrun
        rw [hb0] at hb'
        cases hb'
        have hO1 : ∀ o ∈ S1.obls, o.Holds (runCtx a q c) := fun o ho =>
          hO o (symRun_obls k S1 S hk o ho)
        obtain ⟨t1, hp1, rel1⟩ := entry_step envq hprog hb0 hpro hs (by rw [show (runCtx a q c).s = c.s
          from rfl, hs, pro_pc]) hcq.saved.ok hcq.saved.live h1 hO1
        obtain ⟨t, hp, rel⟩ := symRun_sound envq hprog k S1 S t1 rel1 hk hO
        exact ⟨1 + k, t, hp1.cat hp, rel, hpc⟩
    refine ⟨n, t, hp, rel.pc.trans hpc, ?_, ?_, ?_⟩
    · exact Saved.run (c := runCtx a q c) hcq.saved rel fun p hp => hstk p hp
    · intro k hk
      exact slotOK_holds (hlive k hk) rel (fun k e he => by rw [runCtx, eval_offs]; exact (hcq.vals k e he).1)
        hcq.known
    · rw [rel.scratch, show (runCtx a q c) = {c with offs := offsOf a c q.seedS} from rfl,
        applyWrites_nat a c q.seedS S.writes q.stores _ hwlen hw, hcq.ghost, hcq.stores]
      exact applySt_rel hv c q.stores init0 mem0 c.s.scratch hcq.saved.size hcq.rel0
        fun x hx => ⟨(hcq.stB x hx).2.2.1, (hcq.stB x hx).2.2.2⟩
  · cases h

end NobleByteLev.Native.Refine
