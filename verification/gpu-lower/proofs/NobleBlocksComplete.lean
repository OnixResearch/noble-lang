import NobleBlocksMemory
import NobleBlocksEntry
import NobleBlocksProfiles
import NobleBlocksBuild
import NobleBlocksTiny
import NobleBlocksShort
import NobleBlocksDouble
import NobleBlocksLong
import NobleBlocksFinish

set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)

/-!
The compiler schedules several bookkeeping fragments between successive
arithmetic sites. A Trail bounds *all* fragments; this is also a conservative
upper bound on each seek, including the gap after the last row.
-/
private theorem more_seek {a : Call} {s t : Cpu} {k f : Nat}
    (h : seek a event k s = some t) (le : k ≤ f) : seek a event f s = some t := by
  induction k generalizing s f with
  | zero => cases h
  | succ k ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [seek] at h ⊢
      split <;> rename_i e
      · rw [ite_eq_left e] at h; exact h
      · rw [ite_eq_right e] at h
        obtain ⟨u, step, rest⟩ := Option.bind_eq_some_iff.mp h
        exact Option.bind_eq_some_iff.mpr ⟨u,step,ih rest (by omega)⟩

private theorem across_gap {a : Call} {s t u : Cpu} {k : Nat} {ts : List Token}
    (h : Trail a k s t ts) (empty : ts = []) {d f : Nat}
    (stop : seek a event d t = some u) (le : k+d ≤ f) : seek a event f s = some u := by
  induction h generalizing f d with
  | nil => exact more_seek stop (by omega)
  | quiet silent step =>
    cases f with
    | zero => omega
    | succ f =>
      rw [seek, silent, step]
      exact more_seek stop (by omega)
  | hit => cases empty
  | @cat m n _ _ _ _ _ _ _ ih jh =>
    obtain ⟨left,right⟩ := List.append_eq_nil_iff.mp empty
    exact ih left (jh right stop (f := n+d) (by omega)) (by omega)
  | mono h up ih => exact ih empty stop (by omega)

private theorem cross_visit {a : Call} {s t u : Cpu} {k : Nat} {ts : List Token}
    {r : Chunk} {b : UInt8} {e : W × W} {p : Site} {d f : Nat}
    (h : Trail a k s t ts) (empty : ts = [])
    (v : visit a d t r b e = some (u,p)) (le : k+d ≤ f) :
    visit a f s r b e = some (u,p) := by
  unfold visit at v ⊢
  obtain ⟨z,stop,rest⟩ := Option.bind_eq_some_iff.mp v
  exact Option.bind_eq_some_iff.mpr ⟨z,across_gap h empty stop le,rest⟩

private theorem peel {a : Call} {s t : Cpu} {k f : Nat} {ts : List Token} {x : Token} {xs}
    (h : Trail a k s t ts) (head : ts = x::xs) (enough : k ≤ f) :
    ∃ u p, visit a f s x.r x.b x.e = some (u,p) ∧ result u p = x.v ∧
      outgoing u p = x.out ∧ Trail a k u t xs := by
  induction h generalizing xs f with
  | nil | quiet => cases head
  | @hit s t p r b e pc fit step =>
    cases head
    have idx : siteAt p.pc = some p := by cases p <;> rfl
    have isEvent : event p.pc = true := by cases p <;> rfl
    refine ⟨t,p,?_,rfl,rfl,(Trail.nil _).mono (by omega)⟩
    cases f with
    | zero => omega
    | succ d => simp [visit, seek, pc, isEvent, idx, fit, step]
  | @cat m n s z t left right h₁ h₂ ih jh =>
    cases left with
    | nil =>
      obtain ⟨u,p,v,val,out,rest⟩ := jh head (Nat.le_refl n)
      exact ⟨u,p,cross_visit h₁ rfl v enough,val,out,rest.mono (by omega)⟩
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at head
      obtain ⟨rfl,rfl⟩ := head
      obtain ⟨u,p,v,val,out,rest⟩ := ih (xs := ys) rfl (f := f) (by omega)
      exact ⟨u,p,v,val,out,rest.cat h₂⟩
  | mono h up ih =>
    obtain ⟨u,p,v,val,out,rest⟩ := ih head (f := f) (by omega)
    exact ⟨u,p,v,val,out,rest.mono up⟩

private theorem line_complete {a : Call} {s t : Cpu} {k f : Nat} {b : UInt8} {e : W × W}
    {rs vs : List Chunk} {ts tail : List Token} (h : Line b e rs vs ts)
    (way : Trail a k s t (ts ++ tail)) (hf : k ≤ f) :
    ∃ u, row a f b rs e s = some (u,vs) ∧ Trail a k u t tail := by
  induction h generalizing s with
  | last =>
    obtain ⟨u,p,vis,val,_,rest⟩ := peel way rfl hf
    refine ⟨u,?_,rest⟩
    simp [row, vis, val]
  | @more r v e q rs vs ts full ne _ ih =>
    rw [List.cons_append] at way
    obtain ⟨u,p,vis,val,out,rest⟩ := peel way rfl hf
    obtain ⟨z,run,endPath⟩ := ih rest
    refine ⟨z,?_,endPath⟩
    rw [row]
    simp [vis, val, out, full, run]

theorem batch_complete {a : Call} {s t : Cpu} {k f : Nat} {y : Bytes}
    {rs vs : List Chunk} {ts : List Token} (h : Batch y rs vs ts)
    (way : Trail a k s t ts) (hf : k ≤ f) :
    ∃ u, rows a f y rs s = some (u,vs) ∧ Gap a k u t := by
  induction h generalizing s with
  | nil => exact ⟨s, rfl, way⟩
  | cons line _ ih =>
    obtain ⟨z,r,w⟩ := line_complete line way hf
    obtain ⟨u,g,rest⟩ := ih w
    refine ⟨u,?_,rest⟩
    rw [rows]
    simp [r, g]

private theorem total_after_gap {a : Call} {s t u : Cpu} {k d f : Nat}
    {rs : List Chunk} {acc : W} (gap : Gap a k s t)
    (h : total a d rs acc t = some u) (hf : k+d ≤ f) : total a f rs acc s = some u := by
  induction rs generalizing s t acc k with
  | nil =>
    rw [total] at h ⊢
    obtain ⟨z,stop,rest⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨z,across_gap gap rfl stop hf,rest⟩
  | cons r rs ih =>
    rw [total] at h ⊢
    obtain ⟨z,stop,rest⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨z,across_gap gap rfl stop hf,?_⟩
    dsimp only at rest ⊢
    split at rest; rotate_left; · cases rest
    rename_i e
    rw [ite_eq_left e]
    obtain ⟨q,step,next⟩ := Option.bind_eq_some_iff.mp rest
    exact Option.bind_eq_some_iff.mpr ⟨q,step,ih (.nil q) next (by omega)⟩

private theorem more_run {a : Call} {s t : Cpu} {d f : Nat}
    (h : runMachine a d s = some t) (hf : d ≤ f) : runMachine a f s = some t := by
  induction d generalizing s f with
  | zero =>
    rw [runMachine] at h
    split at h; rotate_left; · cases h
    rename_i e
    cases f <;> simp only [runMachine,e,↓reduceIte,h]
  | succ d ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [runMachine] at h ⊢
      split at h <;> rename_i e
      · rw [ite_eq_left e]; exact h
      · rw [ite_eq_right e]
        obtain ⟨z,step,rest⟩ := Option.bind_eq_some_iff.mp h
        exact Option.bind_eq_some_iff.mpr ⟨z,step,ih rest (by omega)⟩

private theorem run_step {a : Call} {s t u : Cpu} {d f : Nat}
    (st : advance a s = some t) (h : runMachine a d t = some u) (hf : 1+d ≤ f) :
    runMachine a f s = some u := by
  cases f with
  | zero => omega
  | succ f =>
    have live : s.returned = none := by
      simp only [advance] at st
      split at st; rotate_left; · cases st
      rename_i e
      exact Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).2
    rw [runMachine, live, st]
    exact more_run h (by omega)

theorem trail_bound {a : Call} {s t u : Cpu} {k d f : Nat} {ts : List Token}
    (way : Trail a k s t ts) (h : runMachine a d t = some u) (hf : k+d ≤ f) :
    runMachine a f s = some u := by
  induction way generalizing d f with
  | nil => exact more_run h (by omega)
  | quiet _ st | hit _ _ _ _ _ _ st => exact run_step st h hf
  | @cat m n _ _ _ _ _ _ _ ih jh =>
    exact ih (jh h (f := n+d) (by omega)) (by omega)
  | mono _ _ ih => exact ih h (by omega)

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private def cmpState (s : Cpu) (a : Call) (n next : Nat) : Cpu :=
  {s with
    pc := next
    flags := some (flagsOfSub (s.slot 0x98) (w n))
    ok := s.ok && (inFrame a s 0x98 && (s.stack (48+0x98)).isSome) && true}

private def gtSlot (s : Cpu) (n : Nat) := evalCond .ugt (flagsOfSub (s.slot 0x98) (w n))

private def shrink (s : Cpu) (pc : Nat) := if s.pc ≤ pc then compact s else s

private theorem cmp_3d0 (a : Call) (s : Cpu) :
    tick a 0x3d0 s = shrink (if gtSlot s 64 then cmpState s a 64 0x5ef else cmpState s a 64 0x3de) 0x3d0 := by
  rfl

private theorem cmp_5ef (a : Call) (s : Cpu) :
    tick a 0x5ef s = shrink (if gtSlot s 128 then cmpState s a 128 0x79d else cmpState s a 128 0x600) 0x5ef := by
  rfl

private theorem dispatch {a : Call} {s : Cpu} (hs : Tables a s)
    (lk : Lookup a s.scratch) (sm : a.m < 2^64) {p n x y : Nat}
    (hn : n < 2^64) (pc : s.pc = p) (quiet : event p = false) (px : p < x) (py : p < y)
    (cmp : tick a p s = shrink (if gtSlot s n then cmpState s a n x else cmpState s a n y) p) :
    ∃ t, Gap a 1 s t ∧ Tables a t ∧ Lookup a t.scratch ∧ t.pc = if a.m ≤ n then y else x := by
  have m := hs.m.val
  have gt : gtSlot s n = decide (n < a.m) := by
    rw [Bool.eq_iff_iff]
    simp [gtSlot, evalCond, flagsOfSub, m, ← BitVec.toNat_inj, w, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt sm]
    omega
  let t := cmpState s a n (if a.m ≤ n then y else x)
  have ok : t.ok = true := by
    simp only [t, cmpState, hs.ok, inFrame, hs.bp, hs.sp, beq_self_eq_true, show s.stack (48+0x98) = _ from hs.m]
    rfl
  have step : tick a p s = t := by
    rw [cmp, gt]
    by_cases h : a.m ≤ n
    · simp [shrink, t, h, Nat.not_lt.mpr h, cmpState, Nat.not_le.mpr py]
    · simp [shrink, t, h, Nat.lt_of_not_ge h, cmpState, Nat.not_le.mpr px]
  refine ⟨t, .quiet (pc ▸ quiet) ?_, ⟨?_,hs.dst,hs.pitch,hs.bytes,hs.high⟩,lk,rfl⟩
  · simp [advance, pc, step, ok, hs.ok, hs.live]
  · exact {hs.toFrame with ok := ok}

-- Prefix: three prologue fragments, clearing/building the profiles and
-- at most two width tests. Add the bound for the selected row schedule.
private def throughRows (a : Call) := 3 + 128 * (a.m+1) + 2 + rowBound a

private theorem prepend {a : Call} {s : Cpu} {k : Nat}
    (gap : Gap a k (entry a) s) (bound : k ≤ 3 + 128 * (a.m+1) + 2)
    (rowsReady : Produced a s) : ∃ t rs ts,
    Trail a (throughRows a) (entry a) t ts ∧ Batch a.y (seed a.x) rs ts ∧ FinalRow a t rs := by
  obtain ⟨t,rs,ts,path,batch,fin⟩ := rowsReady
  exact ⟨t,rs,ts,(gap.cat path).mono (Nat.add_le_add_right bound _),batch,fin⟩

private theorem all_rows (laws : MemoryRules) {a : Call}
    (hv : a.valid = true) (hm : 0 < a.m) : ∃ t rs ts,
    Trail a (throughRows a) (entry a) t ts ∧ Batch a.y (seed a.x) rs ts ∧ FinalRow a t rs := by
  obtain ⟨s,first,start⟩ := enter hv hm
  by_cases tiny : a.m ≤ 3
  · exact prepend first (by omega) (tinyRows laws hv hm tiny start)
  have lo : 4 ≤ a.m := by omega
  have sm : a.m < 2^64 := by obtain ⟨_,_,_,_⟩ := laws.extent hv; omega
  obtain ⟨seen,rules⟩ := profileRules laws hv lo
  obtain ⟨z,build,tab,lookup,pc⟩ := buildTables laws hv lo start rules
  obtain ⟨v,g₁,tv,lv,pv⟩ := dispatch tab lookup sm (by decide) pc rfl
    (by decide) (by decide) (cmp_3d0 a z)
  have firstTest := (first.cat build).cat g₁
  by_cases short : a.m ≤ 64
  · rw [ite_eq_left short] at pv
    exact prepend firstTest (by omega) (shortRows laws hv lo short tv lv pv)
  rw [ite_eq_right short] at pv
  obtain ⟨u,g₂,tu,lu,pu⟩ := dispatch tv lv sm (by decide) pv rfl
    (by decide) (by decide) (cmp_5ef a v)
  refine prepend (firstTest.cat g₂) (by omega) ?_
  by_cases two : a.m ≤ 128
  · rw [ite_eq_left two] at pu
    exact doubleRows laws hv (by omega) two tu lu pu
  · rw [ite_eq_right two] at pu
    exact longRows laws hv (by omega) tu lu pu

/-- Conservative fragment count for the ordinary machine. The empty input
bypasses the profiling and reduction loops. The bound also suffices as the
checker's per-seek fuel, although no one gap needs the whole budget. -/
def fragmentBound (a : Call) :=
  if a.m = 0 then 4 else throughRows a + 16 * (a.blocks+1)

/-- Completeness: the ABI checks alone suffice. Both runs end in the same
state; no hypothesis about control flow, memory contents or operands. -/
theorem check_complete {a : Call} (hv : a.valid = true) {f : Nat} (hf : fragmentBound a ≤ f) :
    ∃ t, check a f = some t ∧ runMachine a f (entry a) = some t := by
  unfold fragmentBound at hf
  split at hf
  · rename_i h
    obtain ⟨t,checked,ran⟩ := empty_complete hv h (f := f) (by omega)
    exact ⟨t,checked,more_run ran hf⟩
  rename_i pos
  have hm : 0 < a.m := Nat.pos_of_ne_zero pos
  obtain ⟨z,rs,ts,path,batch,fin⟩ := all_rows memoryRules hv hm
  obtain ⟨u,r,gap⟩ := batch_complete batch path (f := f) (by omega)
  obtain ⟨t,reduced,ret,ran⟩ := totalComplete memoryRules hv hm (exitLaw hv) fin
    (f := 16) (Nat.le_refl _)
  have endRows := total_after_gap gap reduced (f := f) (by omega)
  refine ⟨t,?_,trail_bound path ran hf⟩
  obtain ⟨x,y,_⟩ := memoryRules.extent hv
  have ne : a.x ≠ [] := by intro h; rw [h, List.length_nil] at x; omega
  have run : execute a f = some t := by
    simp [execute, ne, r, x, y]
    exact endRows
  simp [check, hv, run, ret]

/-- Every valid call to this exact decoded image returns the optimal cost
in RAX and restores the ABI. No observer occurs in the statement. -/
theorem valid_run {a : Call} (hv : a.valid = true) :
    ∃ t, (∀ f, fragmentBound a ≤ f → runMachine a f (entry a) = some t) ∧
      restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat := by
  obtain ⟨t,h,run⟩ := check_complete hv (Nat.le_refl _)
  exact ⟨t,fun _ le => more_run run le,(check_sound h).2.2⟩

end NobleByteLev.Blocks.Native
