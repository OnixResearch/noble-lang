import NobleBlocksEffects

/-!
A per-invocation translation validator for the 3,660-byte benchmark image.
The only state transitions are machine steps. An observer checks the row
schedule's operands against the previous native row and the ABI byte spans.
Induction transports the outputs through all y rows, including the odd first
row and pairs. It then follows the masked words into the actual reduction,
score slot, and return. The observer never tests RAX against an oracle.
-/
set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)
set_option maxRecDepth 12000
set_option maxHeartbeats 500000

def keep (n : Nat) : Word := BitVec.allOnes 64 >>> (64-n)

def trim (n : Nat) (v : Planes) : Planes := ⟨v.lo &&& keep n, v.hi &&& keep n⟩

private theorem keep_bit {n j : Nat} (bound : n ≤ 64) :
    (keep n).getLsbD j = decide (j < n) := by
  simp only [keep, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem trim_sum (n : Nat) (v : Planes) (bound : n ≤ 64) :
    sumWord (trim n v) 64 = sumWord v n := by
  have h (k : Nat) : sumWord (trim n v) k = sumWord v (min k n) := by
    induction k with
    | zero => simp [sumWord]
    | succ j ih =>
      rw [sumWord, ih]
      by_cases hj : j < n
      · rw [Nat.min_eq_left hj, Nat.min_eq_left (Nat.le_of_lt hj), sumWord]
        simp only [trim, lane, BitVec.getLsbD_and, keep_bit bound, decide_eq_true hj, Bool.and_true]
      · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
        simp [value, trim, lane, keep_bit bound, hj]
  simpa [Nat.min_eq_right bound] using h 64

private theorem mask_iff {v w : Word} {n : Nat} (bound : n ≤ 64) :
    v &&& keep n = w &&& keep n ↔ ∀ j < n, v.getLsbD j = w.getLsbD j := by
  constructor
  · intro h j hj
    have e := congrArg (fun x : Word => x.getLsbD j) h
    simpa only [BitVec.getLsbD_and, keep_bit bound, decide_eq_true hj, Bool.and_true] using e
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    by_cases hj : j < n <;> simp [keep_bit bound, hj, h]

theorem trim_iff {v w : Planes} {n : Nat} (bound : n ≤ 64) :
    trim n v = trim n w ↔ ∀ j < n, lane v j = lane w j := by
  simp only [trim, lane, Packed.Digit.mk.injEq, mask_iff bound]
  exact ⟨fun h j hj => ⟨h.1 j hj, h.2 j hj⟩, fun h => ⟨fun j hj => (h j hj).1, fun j hj => (h j hj).2⟩⟩

-- Only data movement is validated at run time: the operands must be the
-- previous native outputs, the right comparison bits and the predecessor's
-- two edge bits. No computation of scan, emit, sumWord, D or distance.
private def same (n : Nat) (v w : Planes) : Bool :=
  let x := trim n v
  let y := trim n w
  x.lo == y.lo && x.hi == y.hi

private def fits (i : Inputs) (r : Chunk) (b : UInt8) (edge : W × W) : Bool :=
  let n := r.x.length
  n ≤ 64 && same n i.prev r.v && (i.mask &&& keep n) == (eqMask r.x b &&& keep n) &&
    (i.edge, i.carry) == edge

private def event (pc : Nat) : Bool := (siteAt pc).isSome || pc == 0xd2e || pc == 0xe2c

private def visit (a : Call) (fuel : Nat) (s : Cpu) (r : Chunk) (b : UInt8)
    (edge : W × W) : Option (Cpu × Site) := do
  let u ← seek a event fuel s
  let site ← siteAt u.pc
  if u.pc == site.pc && fits (operands u site) r b edge then
    let t ← advance a u
    return (t, site)
  else none

def row (a : Call) (fuel : Nat) (b : UInt8) :
    List Chunk → W × W → Cpu → Option (Cpu × List Chunk)
  | [], _, s => some (s, [])
  | r :: rs, e, s => do
    let (t, site) ← visit a fuel s r b e
    let last := rs.isEmpty
    let out := outgoing t site
    if last || (r.x.length == 64 && out.isSome) then
      let (u, vs) ← row a fuel b rs (out.getD (0,0)) t
      return (u, ⟨r.x, result t site⟩ :: vs)
    else none

def rows (a : Call) (fuel : Nat) : Bytes → List Chunk → Cpu → Option (Cpu × List Chunk)
  | [], rs, s => some (s, rs)
  | b :: bs, rs, s => do
    let (t, next) ← row a fuel b rs (bits zero) s
    rows a fuel bs next t

inductive Agrees : List Chunk → List Chunk → Prop where
  | nil : Agrees [] []
  | cons {x : Bytes} {v w : Planes} {vs ws : List Chunk} :
    trim x.length v = trim x.length w → Agrees vs ws → Agrees (⟨x,v⟩ :: vs) (⟨x,w⟩ :: ws)

theorem agrees_self (rs : List Chunk) : Agrees rs rs := by
  induction rs with
  | nil => exact .nil
  | cons r _ ih => exact .cons rfl ih

def Call.x (a : Call) := (a.input.toList.drop a.xo).take a.m
def Call.y (a : Call) := (a.input.toList.drop a.yo).take a.n

def seed (x : Bytes) := splitRow ((x.length+63)/64) x

def finish (a : Call) (s : Cpu) (pc : Nat) : Option Cpu := do
  if s.pc == pc then
    let t ← advance a s
    if t.pc == 0xe33 then advance a t else none
  else none

def total (a : Call) (fuel : Nat) : List Chunk → W → Cpu → Option Cpu
  | [], acc, s => do
    let u ← seek a event fuel s
    if u.r .rsi == acc then finish a u 0xe2c else none
  | r :: rs, acc, s => do
    let u ← seek a event fuel s
    let v := trim r.x.length r.v
    if u.pc == 0xd2e && r.x.length ≤ 64 && u.r .rsi == acc && u.r .r10 == v.lo && u.r .r11 == v.hi then
      let t ← advance a u
      total a fuel rs (t.r .rsi) t
    else none

def execute (a : Call) (fuel : Nat) : Option Cpu := do
  let x := a.x
  let y := a.y
  if x.isEmpty then
    let s ← seek a (· == 0x073) fuel (entry a)
    if s.slot 0xb8 == BitVec.ofNat 64 y.length then finish a s 0x073 else none
  else
    let (s, rs) ← rows a fuel y (seed x) (entry a)
    total a fuel rs (BitVec.ofNat 64 (y.length - x.length)) s

def restored (a : Call) (t : Cpu) : Bool :=
  t.ok && t.pc == 3660 && t.returned == some (readMem64Le a.stackMem0 a.sp) &&
  t.r .rsp == a.sp + 8 && t.r .rbx == a.regs .rbx && t.r .rbp == a.regs .rbp &&
  t.r .r12 == a.regs .r12 && t.r .r13 == a.regs .r13 && t.r .r14 == a.regs .r14 && t.r .r15 == a.regs .r15

def check (a : Call) (fuel : Nat) : Option Cpu := do
  if a.valid then
    let t ← execute a fuel
    if restored a t then some t else none
  else none

private theorem visit_sound {a : Call} {f : Nat} {s t : Cpu} {site : Site} {r : Chunk}
    {b : UInt8} {e : W × W} (h : visit a f s r b e = some (t,site)) :
    Reaches a s t ∧ ∃ u, t = tick a site.pc u ∧ fits (operands u site) r b e = true := by
  unfold visit at h
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  rename_i props
  obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  have both := Bool.and_eq_true_iff.mp props
  exact ⟨.trans (seek_sound hu).1 (.step hv), u, advance_eq (beq_iff_eq.mp both.1) hv, both.2⟩

private theorem one_word (a : Call) (s : Cpu) (site : Site) (x : Bytes) (v w : Planes) (c : Cell) (b : UInt8)
    (eq : trim x.length v = trim x.length w)
    (h : fits (operands s site) ⟨x, v⟩ b (bits c) = true) :
    trim x.length (result (tick a site.pc s) site) = trim x.length (update ⟨x,w⟩ b c).1.v ∧
    (x.length = 64 → (outgoing (tick a site.pc s) site).isSome = true →
      (outgoing (tick a site.pc s) site).getD (0,0) = bits (update ⟨x,w⟩ b c).2) := by
  simp only [fits, same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨bound, ⟨lo,hi⟩⟩,mask⟩,edge⟩ := h
  have prev : trim x.length (operands s site).prev = trim x.length w :=
    Eq.trans (Packed.Digit.mk.injEq _ _ _ _ |>.mpr ⟨lo,hi⟩) eq
  have lanes := lower_lane_congr (operands s site).prev w (operands s site).mask (eqMask x b) c x.length
    bound ((trim_iff bound).mp prev) ((mask_iff bound).mp mask)
  constructor
  · rw [native_update a s site c edge]
    exact (trim_iff bound).mpr lanes.2
  · intro full has
    obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp has
    rw [he]
    have carry := native_edge a s site c edge e he
    change e = bits (lane (scan w (eqMask x b) c.hi).r (x.length - 1))
    rw [full, carry, lanes.1 63 (by omega)]

private theorem row_sound {a : Call} {f : Nat} {s t : Cpu} {b : UInt8} {e : W × W} {c : Cell}
    {rs ws vs : List Chunk} (agree : Agrees rs ws) (edge : rs ≠ [] → e = bits c)
    (h : row a f b rs e s = some (t,vs)) :
    Reaches a s t ∧ Agrees vs (nextRow b ws c) := by
  induction agree generalizing s vs c e with
  | nil =>
    rw [row] at h
    cases Option.some.inj h
    exact ⟨.refl _, .nil⟩
  | @cons x v w rs ws eq _ ih =>
    rw [row] at h
    obtain ⟨⟨u,site⟩, hu, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h; rotate_left; · cases h
    rename_i good
    obtain ⟨⟨q,vs⟩, hq, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨reach, z, hz, fit⟩ := visit_sound hu
    have one := one_word a z site x v w c b eq (edge (by simp) ▸ fit)
    rw [nextRow]
    have incoming : rs ≠ [] → (outgoing u site).getD (0,0) = bits (update ⟨x,w⟩ b c).2 := by
      intro ne
      simp only [List.isEmpty_eq_false_iff.mpr ne, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at good
      rw [hz] at good ⊢
      exact one.2 good.1 good.2
    obtain ⟨rest, rel⟩ := ih incoming hq
    refine ⟨.trans reach rest, .cons ?_ rel⟩
    rw [hz]
    exact one.1

theorem rows_sound {a : Call} {f : Nat} {s t : Cpu} {y : Bytes} {rs ws vs : List Chunk}
    (agree : Agrees rs ws) (h : rows a f y rs s = some (t,vs)) :
    Reaches a s t ∧ Agrees vs (run y ws) := by
  induction y generalizing rs ws s with
  | nil =>
    rw [rows] at h
    cases Option.some.inj h
    exact ⟨.refl _, agree⟩
  | cons b bs ih =>
    rw [rows] at h
    obtain ⟨⟨u,us⟩,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨reach, rel⟩ := row_sound (c := zero) agree (fun _ => rfl) hu
    obtain ⟨rest, done⟩ := ih rel h
    exact ⟨.trans reach rest, done⟩

private theorem finish_sound {a : Call} {pc : Nat} {s t : Cpu}
    (h : finish a s pc = some t) :
    Reaches a s t ∧ t = tick a 0xe33 (tick a pc s) := by
  unfold finish at h
  split at h; rotate_left; · cases h
  rename_i e
  obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
  split at h; rotate_left; · cases h
  rename_i d
  exact ⟨.trans (.step hu) (.step h), (advance_eq (beq_iff_eq.mp d) h).trans
    (congrArg (tick a 0xe33) (advance_eq (beq_iff_eq.mp e) hu))⟩

private theorem total_sound {a : Call} {f : Nat} {s t : Cpu}
    {acc : W} {rs ws : List Chunk} (sameRow : Agrees rs ws)
    (h : total a f rs acc s = some t) :
    Reaches a s t ∧ t.r .rax = acc + BitVec.ofNat 64 (sumRow ws) := by
  induction sameRow generalizing s acc with
  | nil =>
    rw [total] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    split at h; rotate_left; · cases h
    rename_i e
    obtain ⟨fin, done⟩ := finish_sound h
    refine ⟨.trans (seek_sound hu).1 fin, ?_⟩
    have last := (congrArg (fun k : Cpu => k.r .rax) done).trans (finish_effect a u)
    rw [last, beq_iff_eq.mp e]
    simp [sumRow]
  | @cons x v w vs ws eq _ ih =>
    rw [total] at h
    obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split at h; rotate_left; · cases h
    rename_i hregs
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hregs
    obtain ⟨⟨⟨⟨pc,bound⟩,score⟩,lo⟩,hi⟩ := hregs
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, val⟩ := ih h
    refine ⟨.trans (seek_sound hu).1 (.trans (.step hq) rest), ?_⟩
    have point := congrArg (fun k : Cpu => k.r .rsi) (advance_eq pc hq)
    have add := point.trans (reduce_effect a u)
    rw [val, add, score, lo, hi]
    change acc + swar (trim x.length v).lo (trim x.length v).hi + _ = _
    rw [eq]
    have sum := (swar_ok (trim x.length w).lo (trim x.length w).hi).trans (trim_sum _ w bound)
    rw [sumRow, BitVec.ofNat_add, ← sum, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc]

private theorem lengths {a : Call} (h : a.valid = true) :
    a.x.length ≤ a.y.length ∧ a.y.length ≤ 1073741823 := by
  simp only [Call.valid, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Call.x, Call.y, List.length_take, List.length_drop, Array.length_toList]
  omega

theorem execute_sound {a : Call} {f : Nat} {t : Cpu} (valid : a.valid = true)
    (h : execute a f = some t) : Reaches a (entry a) t ∧ t.r .rax = BitVec.ofNat 64 (D a.x a.y) := by
  simp only [execute] at h
  split at h; rotate_left
  · obtain ⟨⟨s,rs⟩,hs,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨reach, agree⟩ := rows_sound (agrees_self _) hs
    obtain ⟨rest,val⟩ := total_sound agree h
    refine ⟨.trans reach rest, ?_⟩
    rw [← distance_eq, distance, shorterFirst, ite_eq_right (Nat.not_lt.mpr (lengths valid).1), ordered,
      BitVec.ofNat_add]
    exact val
  · rename_i empty
    obtain ⟨s,hs,h⟩ := Option.bind_eq_some_iff.mp h
    split at h; rotate_left; · cases h
    rename_i validN
    obtain ⟨last,done⟩ := finish_sound h
    refine ⟨.trans (seek_sound hs).1 last, ?_⟩
    have move := (congrArg (fun k : Cpu => k.r .rax) done).trans (empty_effect a s)
    rw [move, beq_iff_eq.mp validN, List.isEmpty_iff.mp empty, nil_D]

/-- Soundness, not completeness: the premise is an executable check of the
actual call. No premise about its result, memory trace or lookup contents. -/
theorem check_sound {a : Call} {fuel : Nat} {t : Cpu} (h : check a fuel = some t) :
    a.valid = true ∧ Reaches a (entry a) t ∧ restored a t = true ∧
    (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat := by
  unfold check at h
  split at h; rotate_left; · cases h
  rename_i hv
  obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
  split at h; rotate_left; · cases h
  rename_i ret
  cases Option.some.inj h
  obtain ⟨reach,val⟩ := execute_sound hv hu
  have bound := D_bound a.x a.y
  have len := lengths hv
  have small : D a.x a.y < 2^64 := by omega
  refine ⟨hv, reach, ret, ?_⟩
  rw [val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  exact ⟨rfl, D_optimal a.x a.y⟩

/-- Erase the observer: with sufficiently many fragment steps the ordinary
machine stops at the same RET with the same state for any excess fuel. -/
theorem checked_run {a : Call} {fuel : Nat} {t : Cpu} (h : check a fuel = some t) :
    (∃ k, ∀ n, runMachine a (k+n) (entry a) = some t) ∧
    restored a t = true ∧ (t.r .rax).toNat = D a.x a.y ∧ Optimal a.x a.y (t.r .rax).toNat := by
  obtain ⟨_, reach, ret, correct⟩ := check_sound h
  refine ⟨reaches_return reach ?_, ret, correct⟩
  simp only [restored, Bool.and_eq_true, beq_iff_eq] at ret
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_,addr⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ret
  rw [addr]
  rfl

-- These acceptance proofs are reduced by the kernel, not interpreter guards.
def exampleCall (x y : Bytes) : Call :=
  let regs : RegFile := fun r => match r with
    | .rdi => 0x2000 | .rsi => 0x9000 | .rsp => 0x8008
    | .rdx => BitVec.ofNat 64 x.length | .rcx => BitVec.ofNat 64 y.length
    | _ => BitVec.ofNat 64 (0xa50 + r.enc.toNat)
  ⟨regs, fun _ => 165, (255 :: (x ++ [0] ++ y)).toArray, 1, x.length+2, x.length, y.length⟩

theorem empty_accepted : (check (exampleCall [] [255]) 16).isSome = true := by rfl

theorem tiny_accepted : (check (exampleCall [0] [255]) 16).isSome = true := by rfl

theorem compact_accepted :
    (check (exampleCall [255, 0, 255, 1] [255, 1, 255, 0, 1]) 64).isSome = true := by rfl

theorem truncated_refused : (check (exampleCall [0] [255]) 1).isSome = false := by rfl

-- Changing [rbp-16] to [rbp-24] consumes the incoming edge twice.
-- Both instructions still decode and read initialized, in-frame slots.
def carryProbe (f : Fragment) : Option Word := do
  let a := exampleCall [0] [0]
  let s : Cpu := {entry a with
    pc := f.pc
    r := fun r => match r with
      | .rsp => a.sp - 272 | .rbp => a.sp - 48 | _ => 0
    stack := fun d => some (if d == 48+16 then 1 else 0)}
  let t := evalCode a (← compile f) s
  if t.ok then return (result t .east).hi else none

theorem carry_sensitive :
    carryProbe b6ef = some 1 ∧
    carryProbe {b6ef with bytes := b6ef.bytes.set 23 0xe8} = some 0 := by
  exact ⟨rfl,rfl⟩

end NobleByteLev.Blocks.Native
-- These acceptance proofs are reduced by the kernel, not interpreter guards.
