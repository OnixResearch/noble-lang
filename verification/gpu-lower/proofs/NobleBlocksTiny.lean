import NobleBlocksCuts

set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)
set_option maxRecDepth 20000
set_option maxHeartbeats 32000000


private def setccAl (cc : CondCode) (x : W) (f : X86Flags) : W :=
  (x &&& 0xffffffffffffff00) ||| BitVec.ofNat 64 (evalCond cc f).toNat
private def lowByte (x : W) : W := x &&& 255
private def maskWord (x0 x1 x2 y : W) : W :=
  (lowByte (setccAl .eq x0 (flagsOfSub x0 y)) |||
      (lowByte (setccAl .eq x1 (flagsOfSub x1 y)) <<< 1)) |||
    (lowByte (setccAl .eq x2 (flagsOfSub x2 y)) <<< 2)

private theorem inject_bit (c : Bool) (j : Nat) (hj : j < 64) :
    (inject c).getLsbD j = if j = 0 then c else false := by
  rw [inject, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBool]
  by_cases h : j = 0 <;> simp [h, hj]

private theorem low_setcc (x y : W) :
    lowByte (setccAl .eq x (flagsOfSub x y)) = inject (x == y) := by
  have hnat : BitVec.ofNat 64 ((x == y)).toNat = inject (x == y) := by
    cases h : (x == y) <;> rfl
  have hnot : (0xffffffffffffff00 : W) = ~~~(255:W) := by decide
  rw [lowByte, setccAl, hnot]
  simp only [evalCond, flagsOfSub]
  rw [hnat, BitVec.and_or_distrib_right]
  have hz : (x &&& ~~~(255:W)) &&& 255 = 0 := by
    rw [BitVec.and_assoc, BitVec.not_and_self]
    exact BitVec.and_zero
  have hb : inject (x == y) &&& 255 = inject (x == y) := by
    cases h : (x == y) <;> rfl
  rw [hz, hb]
  exact BitVec.zero_or

private theorem shift_bit (c : Bool) (k j : Nat) (hk : 0 < k) (hj : j < 64) :
    (inject c <<< k).getLsbD j = if j = k then c else false := by
  have hsub : j - k < 64 := Nat.sub_lt_of_lt hj
  rw [BitVec.getLsbD_shiftLeft, inject_bit _ _ hsub]
  by_cases hjk : j = k
  · subst hjk; simp [hj]
  · by_cases hlt : j < k
    · simp [hj, hlt, hjk]
    · have hne : j - k ≠ 0 := by omega
      simp [hj, hlt, hjk, hne]

private theorem maskWord_bit (x0 x1 x2 y : W) (j : Nat) (hj : j < 64) :
    (maskWord x0 x1 x2 y).getLsbD j =
      (if j = 0 then (x0 == y) else if j = 1 then (x1 == y) else if j = 2 then (x2 == y) else false) := by
  rw [maskWord, low_setcc x0, low_setcc x1, low_setcc x2]
  rw [BitVec.getLsbD_or, BitVec.getLsbD_or, inject_bit _ _ hj, shift_bit _ 1 j (by omega) hj,
    shift_bit _ 2 j (by omega) hj]
  by_cases h0 : j = 0
  · subst h0; simp
  by_cases h1 : j = 1
  · subst h1; simp [h0]
  by_cases h2 : j = 2
  · subst h2; simp [h0, h1]
  · simp [h0, h1, h2]

private theorem keep_bit {n j : Nat} (bound : n ≤ 64) :
    (keep n).getLsbD j = decide (j < n) := by
  simp only [keep, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  omega

private theorem mask_iff' {v w : Word} {n : Nat} (bound : n ≤ 64) :
    v &&& keep n = w &&& keep n ↔ ∀ j < n, v.getLsbD j = w.getLsbD j := by
  constructor
  · intro h j hj
    have e := congrArg (fun x : Word => x.getLsbD j) h
    simpa only [BitVec.getLsbD_and, keep_bit bound, decide_eq_true hj, Bool.and_true] using e
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro j _
    by_cases hj : j < n <;> simp [keep_bit bound, hj, h]

private theorem byteW_toNat (b : UInt8) : (byteW b).toNat = b.toNat := by
  simp [byteW]

private theorem byteW_inj {b c : UInt8} (h : byteW b = byteW c) : b = c := by
  apply UInt8.toNat_inj.mp
  have := congrArg BitVec.toNat h
  simpa [byteW_toNat] using this

private theorem byteW_beq (x b : UInt8) : (byteW x == byteW b) = (x == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨byteW_inj, fun h => by rw [h]⟩

private theorem eqMask_bit (x : Bytes) (b : UInt8) (j : Nat) (hj : j < x.length) (hb : x.length ≤ 64) :
    (eqMask x b).getLsbD j = (x[j] == b) := by
  rw [eqMask, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [show j < 64 by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

private theorem getElem?_getD_zero {xs : List UInt8} {k : Nat} (hk : k < xs.length) :
    xs[k]?.getD 0 = xs[k] := by
  rw [List.getElem?_eq_getElem hk]
  simp

private theorem mask_live (a : Call) (hm : 0 < a.m) (hlen : a.x.length = a.m)
    (small : a.m ≤ 3) (b : UInt8) :
    maskWord (byteW (a.x.getD 0 0)) (byteW (a.x.getD (a.m/2) 0))
        (byteW (a.x.getD (a.m-1) 0)) (byteW b) &&& keep a.m =
      eqMask a.x b &&& keep a.m := by
  apply (mask_iff' (by omega)).mpr
  intro j hj
  have hbit := maskWord_bit (byteW (a.x.getD 0 0)) (byteW (a.x.getD (a.m/2) 0))
    (byteW (a.x.getD (a.m-1) 0)) (byteW b) j (by omega)
  rw [hbit, byteW_beq, byteW_beq, byteW_beq]
  rw [eqMask_bit a.x b j (by rw [hlen]; exact hj) (by rw [hlen]; omega)]
  have hm1 : a.m = 1 ∨ a.m = 2 ∨ a.m = 3 := by omega
  rcases hm1 with h1 | h2 | h3
  · have hp : a.m/2 = 0 := by omega
    have hq : a.m-1 = 0 := by omega
    have hx0 : 0 < a.x.length := by omega
    rw [hp, hq]
    rcases j with _ | j
    · simp [getElem?_getD_zero (k:=0) hx0]
    · exfalso; omega
  · have hp : a.m/2 = 1 := by omega
    have hq : a.m-1 = 1 := by omega
    have hx0 : 0 < a.x.length := by omega
    have hx1 : 1 < a.x.length := by omega
    rw [hp, hq]
    rcases j with _ | j
    · simp [getElem?_getD_zero (k:=0) hx0]
    · rcases j with _ | j
      · simp [getElem?_getD_zero (k:=1) hx1]
      · exfalso; omega
  · have hp : a.m/2 = 1 := by omega
    have hq : a.m-1 = 2 := by omega
    have hx0 : 0 < a.x.length := by omega
    have hx1 : 1 < a.x.length := by omega
    have hx2 : 2 < a.x.length := by omega
    rw [hp, hq]
    rcases j with _ | j
    · simp [getElem?_getD_zero (k:=0) hx0]
    · rcases j with _ | j
      · simp [getElem?_getD_zero (k:=1) hx1]
      · rcases j with _ | j
        · simp [getElem?_getD_zero (k:=2) hx2]
        · exfalso; omega

private theorem stepEq_slot (a : Call) (s : Cpu) (r : Gpr) (disp : W) :
    step a s (.load false r ⟨.rbp, none, disp⟩) =
      { s with r := updateReg s.r r (s.slot ((-disp).toNat))
               ok := s.ok && (inFrame a s ((-disp).toNat) && (s.stack (48+(-disp).toNat)).isSome) } := by
  rfl

private theorem stepEq_idx (a : Call) (s : Cpu) :
    step a s (.load true .r9 ⟨.rdx, some .rcx, 0⟩) =
      { s with r := updateReg s.r .r9 ((loadHeap a s (s.r .rdx + s.r .rcx) true).getD 0)
               ok := s.ok && (loadHeap a s (s.r .rdx + s.r .rcx) true).isSome } := by
  rfl

private theorem stepEq_cmp (a : Call) (s : Cpu) (x y : Gpr) :
    step a s (.reg (.cmpRR x y)) = { s with flags := some (flagsOfSub (s.r x) (s.r y)) } := by rfl

private theorem stepEq_setcc (a : Call) (s : Cpu) (cc : CondCode) :
    step a s (.reg (.setccAl cc)) =
      { s with r := updateReg s.r .rax ((s.r .rax &&& 0xffffffffffffff00) ||| BitVec.ofNat 64 (evalCond cc (s.flags.getD .zero)).toNat)
               ok := s.ok && s.flags.isSome } := by rfl

private theorem stepEq_movzx (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.reg (.movzxAl r)) = { s with r := updateReg s.r r (s.r .rax &&& 255) } := by rfl

private theorem stepEq_movrr (a : Call) (s : Cpu) (x y : Gpr) :
    step a s (.reg (.movRR x y)) = { s with r := updateReg s.r x (s.r y) } := by rfl

private theorem stepEq_shift (a : Call) (s : Cpu) (op : ShiftOp) (r : Gpr) (n : UInt8) :
    step a s (.reg (.shiftImm8 op r n)) =
      { s with r := updateReg s.r r (evalShiftOp op (s.r r) n.toNat)
               flags := none } := by rfl

private theorem stepEq_alu (a : Call) (s : Cpu) (op : AluOp) (x y : Gpr) :
    step a s (.reg (.aluRR op x y)) =
      { s with r := updateReg s.r x (evalAluOp op (s.r x) (s.r y))
               flags := none } := by rfl

private def code145 : Code := ⟨0x145, 0x194, [
  .load false .rdx ⟨.rbp, none, 0xffffffffffffff98⟩,
  .load false .rcx ⟨.rbp, none, 0xfffffffffffffff8⟩,
  .load true .r9 ⟨.rdx, some .rcx, 0⟩,
  .load false .rax ⟨.rbp, none, 0xffffffffffffffe0⟩,
  .reg (.cmpRR .rax .r9),
  .reg (.setccAl .eq),
  .reg (.movzxAl .rsi),
  .load false .rax ⟨.rbp, none, 0xffffffffffffffe8⟩,
  .reg (.cmpRR .rax .r9),
  .reg (.setccAl .eq),
  .reg (.movzxAl .r10),
  .load false .rax ⟨.rbp, none, 0xfffffffffffffff0⟩,
  .reg (.cmpRR .rax .r9),
  .reg (.setccAl .eq),
  .reg (.movzxAl .r11),
  .reg (.movRR .r9 .r10),
  .reg (.shiftImm8 .shl .r9 1),
  .reg (.movRR .rdi .r11),
  .reg (.shiftImm8 .shl .rdi 2),
  .reg (.movRR .r10 .rsi),
  .reg (.aluRR .bor .r10 .r9),
  .reg (.movRR .r9 .r10),
  .reg (.aluRR .bor .r9 .rdi)]⟩

private theorem atpc_145 : atPC 0x145 = some code145 := by rfl

private theorem tick_145_eq (a : Call) (s : Cpu) : tick a 0x145 s = evalCode a code145 s := by
  rw [tick]
  simp only [atpc_145]
  have hp : (evalCode a code145 s).pc = 0x194 := by rfl
  rw [hp]
  rfl

private theorem loadHeap_scratch (a : Call) {s t : Cpu} (h : s.scratch = t.scratch) (addr : W) :
    loadHeap a s addr true = loadHeap a t addr true := by
  unfold loadHeap; rw [h]

private theorem inFrame_rbp {a : Call} {s : Cpu} {d : Nat} (h : inFrame a s d = true) :
    s.r .rbp = a.sp - 48 := by
  have H := h
  simp only [inFrame, Bool.and_eq_true, beq_iff_eq] at H
  exact H.1.1.1.1

private theorem inFrame_rsp {a : Call} {s : Cpu} {d : Nat} (h : inFrame a s d = true) :
    s.r .rsp = a.sp - 272 := by
  have H := h
  simp only [inFrame, Bool.and_eq_true, beq_iff_eq] at H
  exact H.1.1.1.2
private theorem d98 : ((-0xffffffffffffff98 : W)).toNat = 104 := by decide
private theorem d8 : ((-0xfffffffffffffff8 : W)).toNat = 8 := by decide
private theorem de0 : ((-0xffffffffffffffe0 : W)).toNat = 32 := by decide
private theorem de8 : ((-0xffffffffffffffe8 : W)).toNat = 24 := by decide
private theorem df0 : ((-0xfffffffffffffff0 : W)).toNat = 16 := by decide

private theorem ok_145_true (a : Call) (s : Cpu) (hok : s.ok = true)
    (h68 : inFrame a s 0x68 = true) (hs68 : (s.stack (48+0x68)).isSome = true)
    (hs08 : (s.stack (48+0x08)).isSome = true) (hs20 : (s.stack (48+0x20)).isSome = true)
    (hs18 : (s.stack (48+0x18)).isSome = true) (hs10 : (s.stack (48+0x10)).isSome = true)
    (hload : (loadHeap a s (s.slot 0x68 + s.slot 0x08) true).isSome = true) :
    (tick a 0x145 s).ok = true := by
  rw [tick_145_eq]
  unfold evalCode
  simp only [code145, List.foldl_cons, List.foldl_nil]
  simp only [stepEq_slot, stepEq_idx, stepEq_cmp, stepEq_setcc, stepEq_movzx,
    stepEq_movrr, stepEq_shift, stepEq_alu]
  simp only [inFrame, updateReg, Cpu.slot, Bool.and_eq_true, beq_iff_eq,
    hok, d98, d8, de0, de8, df0, hs68, hs08, hs20, hs18, hs10]
  repeat' apply And.intro
  all_goals (try trivial)
  all_goals (try decide)
  all_goals (try (exact inFrame_rbp h68))
  all_goals (try (exact inFrame_rsp h68))
  all_goals
    rw [loadHeap_scratch (a := a) (t := s) (by rfl)]
    simpa [Cpu.slot] using hload

private def shrink (s : Cpu) (pc : Nat) : Cpu := if s.pc ≤ pc then compact s else s

private def jaeC (s : Cpu) : Bool := evalCond .uge (flagsOfSub (s.slot 0x08) (s.slot 0xb8))

private def tiny131 (a : Call) (s : Cpu) (next : Nat) : Cpu :=
  { s with pc := next
           r := updateReg (updateReg s.r .rax (s.slot 0x08)) .rcx (s.slot 0xb8)
           flags := some (flagsOfSub (s.slot 0x08) (s.slot 0xb8))
           ok := (s.ok && (inFrame a s 0x08 && (s.stack (48+0x08)).isSome) &&
                   (inFrame a s 0xb8 && (s.stack (48+0xb8)).isSome)) && true }

private theorem tick_131_eq (a : Call) (s : Cpu) :
    tick a 0x131 s = shrink (if jaeC s then tiny131 a s 0x1f6 else tiny131 a s 0x145) 0x131 := by
  rfl

private theorem jae_false {x y : W} (h : x.toNat < y.toNat) :
    evalCond .uge (flagsOfSub x y) = false := by
  simp [evalCond, flagsOfSub, decide_eq_true_iff.mpr h]

private theorem w_toNat_lt {i n : Nat} (hi : i < n) (hn : n < 2^64) :
    (w i).toNat < (w n).toNat := by
  rw [w, w, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact hi

private theorem shrink_fwd {s : Cpu} {pc : Nat} (h : pc < s.pc) : shrink s pc = s := by
  simp [shrink, Nat.not_le.mpr h]

private theorem shrink_bwd {s : Cpu} {pc : Nat} (h : s.pc ≤ pc) : shrink s pc = compact s := by
  simp [shrink, h]

private theorem tiny131_pc (a : Call) (s : Cpu) (next : Nat) : (tiny131 a s next).pc = next := by rfl
private theorem tiny131_stack (a : Call) (s : Cpu) (next : Nat) (d : Nat) :
    (tiny131 a s next).stack d = s.stack d := by rfl
private theorem tiny131_scratch (a : Call) (s : Cpu) (next : Nat) :
    (tiny131 a s next).scratch = s.scratch := by rfl
private theorem tiny131_ret (a : Call) (s : Cpu) (next : Nat) :
    (tiny131 a s next).returned = s.returned := by rfl
private theorem tiny131_rbp (a : Call) (s : Cpu) (next : Nat) :
    (tiny131 a s next).r .rbp = s.r .rbp := by rfl
private theorem tiny131_rsp (a : Call) (s : Cpu) (next : Nat) :
    (tiny131 a s next).r .rsp = s.r .rsp := by rfl
private theorem tiny131_rbx (a : Call) (s : Cpu) (next : Nat) :
    (tiny131 a s next).r .rbx = s.r .rbx := by rfl
private theorem tiny131_r12 (a : Call) (s : Cpu) (next : Nat) :
    (tiny131 a s next).r .r12 = s.r .r12 := by rfl
private theorem tiny131_r8 (a : Call) (s : Cpu) (next : Nat) :
    (tiny131 a s next).r .r8 = s.r .r8 := by rfl
private theorem tiny131_ok (a : Call) (s : Cpu) (next : Nat) :
    (tiny131 a s next).ok = ((s.ok && (inFrame a s 0x08 && (s.stack (48+0x08)).isSome) &&
      (inFrame a s 0xb8 && (s.stack (48+0xb8)).isSome)) && true) := by rfl

private theorem pc_194 (a : Call) (s : Cpu) : (tick a 0x194 s).pc = 0x1e6 := by rfl
private theorem ok_194 (a : Call) (s : Cpu) : (tick a 0x194 s).ok = s.ok := by rfl
private theorem ret_194 (a : Call) (s : Cpu) : (tick a 0x194 s).returned = s.returned := by rfl
private theorem rsp_194 (a : Call) (s : Cpu) : (tick a 0x194 s).r .rsp = s.r .rsp := by rfl
private theorem rbp_194 (a : Call) (s : Cpu) : (tick a 0x194 s).r .rbp = s.r .rbp := by rfl
private theorem rbx_194 (a : Call) (s : Cpu) : (tick a 0x194 s).r .rbx = s.r .rbx := by rfl
private theorem stack_194 (a : Call) (s : Cpu) (d : Nat) : (tick a 0x194 s).stack d = s.stack d := by rfl
private theorem scratch_194 (a : Call) (s : Cpu) : (tick a 0x194 s).scratch = s.scratch := by rfl
private theorem lo_194 (a : Call) (s : Cpu) :
    (tick a 0x194 s).r .r12 = (result (tick a 0x194 s) .tiny).lo := by rfl
private theorem hi_194 (a : Call) (s : Cpu) :
    (tick a 0x194 s).r .r8 = (result (tick a 0x194 s) .tiny).hi := by rfl

private def tinyInc (a : Call) (s : Cpu) : Cpu :=
  { s with pc := 0x131
           r := updateReg s.r .rax (s.slot 0x08 + 1)
           flags := none
           stack := fun k => if k == 56 then some (s.slot 0x08 + 1) else s.stack k
           ok := ((s.ok && (inFrame a s 0x08 && (s.stack (48+0x08)).isSome)) && inFrame a s 0x08) }

private theorem tick_1e6_eq (a : Call) (s : Cpu) : tick a 0x1e6 s = compact (tinyInc a s) := by
  rfl

private theorem inc_pc (a : Call) (s : Cpu) : (tinyInc a s).pc = 0x131 := by rfl
private theorem inc_ok (a : Call) (s : Cpu) :
    (tinyInc a s).ok = ((s.ok && (inFrame a s 0x08 && (s.stack (48+0x08)).isSome)) && inFrame a s 0x08) := by rfl
private theorem inc_ret (a : Call) (s : Cpu) : (tinyInc a s).returned = s.returned := by rfl
private theorem inc_rbp (a : Call) (s : Cpu) : (tinyInc a s).r .rbp = s.r .rbp := by rfl
private theorem inc_rsp (a : Call) (s : Cpu) : (tinyInc a s).r .rsp = s.r .rsp := by rfl
private theorem inc_rbx (a : Call) (s : Cpu) : (tinyInc a s).r .rbx = s.r .rbx := by rfl
private theorem inc_r12 (a : Call) (s : Cpu) : (tinyInc a s).r .r12 = s.r .r12 := by rfl
private theorem inc_r8 (a : Call) (s : Cpu) : (tinyInc a s).r .r8 = s.r .r8 := by rfl
private theorem inc_scratch (a : Call) (s : Cpu) : (tinyInc a s).scratch = s.scratch := by rfl
private theorem inc_stack (a : Call) (s : Cpu) (d : Nat) :
    (tinyInc a s).stack d = (if d == 56 then some (s.slot 0x08 + 1) else s.stack d) := by rfl
private theorem inc_slot8 (a : Call) (s : Cpu) : (tinyInc a s).slot 0x08 = s.slot 0x08 + 1 := by rfl


private theorem stepEq_load_rbx0 (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.load true r ⟨.rbx, none, 0⟩) =
      { s with r := updateReg s.r r ((loadHeap a s (s.r .rbx) true).getD 0)
               ok := s.ok && (loadHeap a s (s.r .rbx) true).isSome } := by rfl

private theorem stepEq_load_rbx8 (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.load true r ⟨.rbx, some .r8, 0⟩) =
      { s with r := updateReg s.r r ((loadHeap a s (s.r .rbx + s.r .r8) true).getD 0)
               ok := s.ok && (loadHeap a s (s.r .rbx + s.r .r8) true).isSome } := by rfl

private theorem stepEq_load_rbxc (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.load true r ⟨.rbx, some .rcx, 0⟩) =
      { s with r := updateReg s.r r ((loadHeap a s (s.r .rbx + s.r .rcx) true).getD 0)
               ok := s.ok && (loadHeap a s (s.r .rbx + s.r .rcx) true).isSome } := by rfl

private theorem stepEq_storeSlot (a : Call) (s : Cpu) (r : Gpr) (disp : W) :
    step a s (.store false ⟨.rbp, none, disp⟩ r) =
      { s with stack := fun k => if k == (48+(-disp).toNat) then some (s.r r) else s.stack k
               ok := s.ok && inFrame a s ((-disp).toNat) } := by rfl

private theorem stepEq_xor (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.reg (.xorSelf32 r)) = { s with r := updateReg s.r r 0, flags := none } := by rfl

private theorem stepEq_movImm (a : Call) (s : Cpu) (r : Gpr) (v : W) :
    step a s (.reg (.movImm64 r v)) = { s with r := updateReg s.r r v } := by rfl


private theorem upd_r8_rbx (f : RegFile) (v : W) : updateReg f .r8 v .rbx = f .rbx := by
  rw [updateReg_ne f (v := v) (r := .r8) (r' := .rbx) (by decide)]
private theorem upd_rax_rbx (f : RegFile) (v : W) : updateReg f .rax v .rbx = f .rbx := by
  rw [updateReg_ne f (v := v) (r := .rax) (r' := .rbx) (by decide)]
private theorem upd_rcx_rbx (f : RegFile) (v : W) : updateReg f .rcx v .rbx = f .rbx := by
  rw [updateReg_ne f (v := v) (r := .rcx) (r' := .rbx) (by decide)]
private theorem upd_r8_rcx (f : RegFile) (v : W) : updateReg f .r8 v .rcx = f .rcx := by
  rw [updateReg_ne f (v := v) (r := .r8) (r' := .rcx) (by decide)]
private theorem upd_rax_rcx (f : RegFile) (v : W) : updateReg f .rax v .rcx = f .rcx := by
  rw [updateReg_ne f (v := v) (r := .rax) (r' := .rcx) (by decide)]
private theorem upd_rax_r8 (f : RegFile) (v : W) : updateReg f .rax v .r8 = f .r8 := by
  rw [updateReg_ne f (v := v) (r := .rax) (r' := .r8) (by decide)]

private theorem stepEq_movImm32S (a : Call) (s : Cpu) (r : Gpr) (v : BitVec 32) :
    step a s (.reg (.movImm32S r v)) = { s with r := updateReg s.r r (v.signExtend 64) } := by rfl


private theorem mask_145 (a : Call) (s : Cpu) :
    (tick a 0x145 s).r .r9 = maskWord (s.slot 0x20) (s.slot 0x18) (s.slot 0x10)
      ((loadHeap a s (s.slot 0x68 + s.slot 0x08) true).getD 0) := by rfl

private theorem same_self (n : Nat) (v : Planes) : same n v v = true := by
  simp [same, trim]

private theorem w_succ (i : Nat) : w i + 1 = w (i+1) := by
  simp [w, BitVec.ofNat_add]

private theorem bits_zero : bits zero = ((0 : W), (0 : W)) := by rfl

private theorem fits_tiny (a : Call) (s : Cpu) (v : Planes) (b : UInt8)
    (hvlo : s.r .r12 = v.lo) (hvhi : s.r .r8 = v.hi)
    (hlen : a.x.length ≤ 64)
    (hmask : s.r .r9 &&& keep a.x.length = eqMask a.x b &&& keep a.x.length) :
    fits (operands s .tiny) ⟨a.x, v⟩ b (bits zero) = true := by
  simp [fits, same, trim, operands, bits, zero, inject, hvlo, hvhi, hlen, hmask]

private theorem compact_ok (s : Cpu) : (compact s).ok = s.ok := by rfl
private theorem compact_ret (s : Cpu) : (compact s).returned = s.returned := by rfl
private theorem compact_pc (s : Cpu) : (compact s).pc = s.pc := by rfl
private theorem compact_scratch (s : Cpu) : (compact s).scratch = s.scratch := by rfl


private theorem pc_145 (a : Call) (s : Cpu) : (tick a 0x145 s).pc = 0x194 := by rfl
private theorem r12_145 (a : Call) (s : Cpu) : (tick a 0x145 s).r .r12 = s.r .r12 := by rfl
private theorem r8_145 (a : Call) (s : Cpu) : (tick a 0x145 s).r .r8 = s.r .r8 := by rfl
private theorem rbx_145 (a : Call) (s : Cpu) : (tick a 0x145 s).r .rbx = s.r .rbx := by rfl
private theorem rsp_145 (a : Call) (s : Cpu) : (tick a 0x145 s).r .rsp = s.r .rsp := by rfl
private theorem rbp_145 (a : Call) (s : Cpu) : (tick a 0x145 s).r .rbp = s.r .rbp := by rfl
private theorem ret_145 (a : Call) (s : Cpu) : (tick a 0x145 s).returned = s.returned := by rfl
private theorem stack_145 (a : Call) (s : Cpu) (d : Nat) : (tick a 0x145 s).stack d = s.stack d := by rfl
private theorem scratch_145 (a : Call) (s : Cpu) : (tick a 0x145 s).scratch = s.scratch := by rfl

private theorem w_shr1 {m : Nat} (hm : m < 2^64) : (w m) >>> 1 = w (m/2) := by
  apply BitVec.eq_of_toNat_eq
  rw [w, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, Nat.shiftRight_eq_div_pow,
    w, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem frame_of_eqs {a : Call} {s t : Cpu} (hs : Frame a s)
    (hok : t.ok = s.ok) (hret : t.returned = s.returned)
    (hrsp : t.r .rsp = s.r .rsp) (hrbp : t.r .rbp = s.r .rbp)
    (hst : ∀ d, d % 8 = 0 → d ≤ 272 → d ≠ 56 → t.stack d = s.stack d)
    (hscr : t.scratch = s.scratch) : Frame a t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hok]; exact hs.ok
  · rw [hret]; exact hs.live
  · rw [hrsp]; exact hs.sp
  · rw [hrbp]; exact hs.bp
  · rw [hst 8 (by decide) (by omega) (by decide)]; exact hs.bx
  · rw [hst 16 (by decide) (by omega) (by decide)]; exact hs.r12
  · rw [hst 24 (by decide) (by omega) (by decide)]; exact hs.r13
  · rw [hst 32 (by decide) (by omega) (by decide)]; exact hs.r14
  · rw [hst 40 (by decide) (by omega) (by decide)]; exact hs.r15
  · rw [hst 48 (by decide) (by omega) (by decide)]; exact hs.rbp
  · rw [hscr]; exact hs.size
  · show t.stack 200 = some (w a.m); rw [hst 200 (by decide) (by omega) (by decide)]; exact hs.m
  · show t.stack 232 = some (w a.n); rw [hst 232 (by decide) (by omega) (by decide)]; exact hs.n
  · show t.stack 264 = some (w (a.m-1)); rw [hst 264 (by decide) (by omega) (by decide)]; exact hs.prev
  · show t.stack 216 = some (w (a.blocks-1)); rw [hst 216 (by decide) (by omega) (by decide)]; exact hs.whole
  · show t.stack 256 = some (w a.blocks); rw [hst 256 (by decide) (by omega) (by decide)]; exact hs.count
  · show t.stack 128 = some a.base; rw [hst 128 (by decide) (by omega) (by decide)]; exact hs.base
  · show t.stack 152 = some a.yptr; rw [hst 152 (by decide) (by omega) (by decide)]; exact hs.yptr


private def code0f2 : Code := ⟨0x0f2, 0x131, [
  .load false .r8 ⟨.rbp, none, 0xffffffffffffff68⟩,
  .reg (.shiftImm8 .shr .r8 1),
  .load true .rax ⟨.rbx, none, 0⟩,
  .store false ⟨.rbp, none, 0xffffffffffffffe0⟩ .rax,
  .load true .rax ⟨.rbx, some .r8, 0⟩,
  .store false ⟨.rbp, none, 0xffffffffffffffe8⟩ .rax,
  .load false .rcx ⟨.rbp, none, 0xffffffffffffff28⟩,
  .load true .rax ⟨.rbx, some .rcx, 0⟩,
  .store false ⟨.rbp, none, 0xfffffffffffffff0⟩ .rax,
  .reg (.xorSelf32 .r12),
  .reg (.movImm32S .r8 0xffffffff),
  .reg (.xorSelf32 .r14),
  .reg (.xorSelf32 .r13),
  .reg (.xorSelf32 .rax),
  .store false ⟨.rbp, none, 0xfffffffffffffff8⟩ .rax]⟩

private theorem atpc_0f2 : atPC 0x0f2 = some code0f2 := by rfl

private theorem tick_0f2_eq (a : Call) (s : Cpu) : tick a 0x0f2 s = evalCode a code0f2 s := by
  rw [tick]
  simp only [atpc_0f2]
  have hp : (evalCode a code0f2 s).pc = 0x131 := by rfl
  rw [hp]
  rfl

private theorem d98f : ((-0xffffffffffffff68 : W)).toNat = 152 := by decide
private theorem dd8 : ((-0xffffffffffffff28 : W)).toNat = 216 := by decide

private theorem ok_0f2_true (a : Call) (s : Cpu) (hok : s.ok = true) (hn : a.m < 2^64)
    (hm98 : s.slot 0x98 = w a.m) (hd8 : s.slot 0xd8 = w (a.m-1))
    (h98 : inFrame a s 0x98 = true) (hs98 : (s.stack (48+0x98)).isSome = true)
    (_hsd8 : (s.stack (48+0xd8)).isSome = true)
    (_hx0 : (loadHeap a s (s.r .rbx) true).isSome = true)
    (_hx1 : (loadHeap a s (s.r .rbx + w (a.m/2)) true).isSome = true)
    (hx2 : (loadHeap a s (s.r .rbx + w (a.m-1)) true).isSome = true) :
    (tick a 0x0f2 s).ok = true := by
  have hm98' : (s.stack (48+152)).getD 0 = w a.m := by simpa [Cpu.slot] using hm98
  have hd8' : (s.stack (48+216)).getD 0 = w (a.m-1) := by simpa [Cpu.slot] using hd8
  have hd8'' : (s.stack 264).getD 0 = w (a.m-1) := by simpa using hd8'
  have hd8''' : (s.stack 264).getD (0#64) = w (a.m-1) := by simpa using hd8''
  have u1 : UInt8.toNat 1 = 1 := rfl
  rw [tick_0f2_eq]
  unfold evalCode
  simp only [code0f2, List.foldl_cons, List.foldl_nil]
  simp only [stepEq_slot, stepEq_load_rbx0, stepEq_load_rbx8, stepEq_load_rbxc,
    stepEq_storeSlot, stepEq_xor, stepEq_movImm32S, stepEq_shift]
  simp only [inFrame, updateReg_eq, upd_r8_rbx, upd_rax_rbx, upd_rcx_rbx, upd_rax_r8, evalShiftOp,
    Cpu.slot, Bool.and_eq_true, beq_iff_eq, hok, d98f, dd8, de0, de8, df0, d8, hs98, hm98', u1, w_shr1 hn]
  -- `trivial` closes the remaining slot and byte-load conditions by assumption.
  repeat' apply And.intro
  all_goals (try trivial)
  all_goals (try decide)
  all_goals (try (exact inFrame_rbp h98))
  all_goals (try (exact inFrame_rsp h98))
  all_goals
    rw [loadHeap_scratch (a := a) (t := s) (by rfl)]
  simp
  simpa [hd8'''] using hx2

private structure TinyAt (a : Call) (s : Cpu) (i : Nat) (v : Planes) : Prop extends Frame a s where
  dst : Has s 0x78 a.base
  xptr : s.r .rbx = a.xptr
  pc : s.pc = 0x131
  idx : Has s 0x08 (w i)
  lo : s.r .r12 = v.lo
  hi : s.r .r8 = v.hi
  p0 : Has s 0x20 (byteW (a.x.getD 0 0))
  p1 : Has s 0x18 (byteW (a.x.getD (a.m/2) 0))
  p2 : Has s 0x10 (byteW (a.x.getD (a.m-1) 0))

private theorem frame_inFrame {a : Call} {s : Cpu} (hs : Frame a s) (d : Nat)
    (h8 : 8 ≤ d) (h224 : d ≤ 224) (hmod : d % 8 = 0) : inFrame a s d = true := by
  simp [inFrame, hs.bp, hs.sp, h8, h224, hmod]

private theorem has_some {s : Cpu} {off : Nat} {v : W} (h : Has s off v) :
    (s.stack (48+off)).isSome = true := by
  rw [show s.stack (48+off) = some v from h]; rfl

private theorem uge_self (x : W) : evalCond .uge (flagsOfSub x x) = true := by
  simp [evalCond, flagsOfSub]

section
variable {a : Call} {s : Cpu} {i : Nat} {v : Planes}

private theorem tick_131_go (laws : MemoryRules) (hv : a.valid = true) (hs : TinyAt a s i v) (hin : i < a.n) :
    tick a 0x131 s = tiny131 a s 0x145 := by
  have hn : a.n < 2^64 := by have := (MemoryRules.extent laws hv).2.2.2; omega
  have hlt : (s.slot 0x08).toNat < (s.slot 0xb8).toNat := by
    rw [hs.idx.val, hs.n.val]
    exact w_toNat_lt hin hn
  have hf : jaeC s = false := jae_false hlt
  rw [tick_131_eq, hf]
  simp [shrink, tiny131]

private theorem tick_131_exit (hs : TinyAt a s i v) (hin : i = a.n) :
    tick a 0x131 s = tiny131 a s 0x1f6 := by
  have ht : jaeC s = true := by
    simp only [jaeC]
    rw [hs.idx.val, hs.n.val, hin]
    exact uge_self _
  rw [tick_131_eq, ht]
  simp [shrink, tiny131]

end


private abbrev S1 (a : Call) (s : Cpu) : Cpu := tiny131 a s 0x145
private abbrev S2 (a : Call) (s : Cpu) : Cpu := tick a 0x145 (S1 a s)
private abbrev S3 (a : Call) (s : Cpu) : Cpu := tick a 0x194 (S2 a s)
private abbrev S4 (a : Call) (s : Cpu) : Cpu := tick a 0x1e6 (S3 a s)

private theorem S1_pc (a : Call) (s : Cpu) : (S1 a s).pc = 0x145 := by rfl
private theorem S1_rbp (a : Call) (s : Cpu) : (S1 a s).r .rbp = s.r .rbp := by rfl
private theorem S1_rsp (a : Call) (s : Cpu) : (S1 a s).r .rsp = s.r .rsp := by rfl
private theorem S1_rbx (a : Call) (s : Cpu) : (S1 a s).r .rbx = s.r .rbx := by rfl
private theorem S1_r12 (a : Call) (s : Cpu) : (S1 a s).r .r12 = s.r .r12 := by rfl
private theorem S1_r8 (a : Call) (s : Cpu) : (S1 a s).r .r8 = s.r .r8 := by rfl
private theorem S1_ret (a : Call) (s : Cpu) : (S1 a s).returned = s.returned := by rfl
private theorem S1_stack (a : Call) (s : Cpu) (d : Nat) : (S1 a s).stack d = s.stack d := by rfl
private theorem S1_scratch (a : Call) (s : Cpu) : (S1 a s).scratch = s.scratch := by rfl
private theorem S1_ok (a : Call) (s : Cpu) :
    (S1 a s).ok = ((s.ok && (inFrame a s 0x08 && (s.stack (48+0x08)).isSome) &&
      (inFrame a s 0xb8 && (s.stack (48+0xb8)).isSome)) && true) := by rfl
private theorem S1_inFrame (a : Call) (s : Cpu) (d : Nat) :
    inFrame a (S1 a s) d = inFrame a s d := by
  simp [inFrame, S1, tiny131, updateReg_ne]

private theorem S2_pc (a : Call) (s : Cpu) : (S2 a s).pc = 0x194 := by
  rw [S2]; exact pc_145 a (S1 a s)
private theorem S2_rbp (a : Call) (s : Cpu) : (S2 a s).r .rbp = s.r .rbp := by
  rw [S2, rbp_145, S1_rbp]
private theorem S2_rsp (a : Call) (s : Cpu) : (S2 a s).r .rsp = s.r .rsp := by
  rw [S2, rsp_145, S1_rsp]
private theorem S2_rbx (a : Call) (s : Cpu) : (S2 a s).r .rbx = s.r .rbx := by
  rw [S2, rbx_145, S1_rbx]
private theorem S2_r12 (a : Call) (s : Cpu) : (S2 a s).r .r12 = s.r .r12 := by
  rw [S2, r12_145, S1_r12]
private theorem S2_r8 (a : Call) (s : Cpu) : (S2 a s).r .r8 = s.r .r8 := by
  rw [S2, r8_145, S1_r8]
private theorem S2_ret (a : Call) (s : Cpu) : (S2 a s).returned = s.returned := by
  rw [S2, ret_145, S1_ret]
private theorem S2_stack (a : Call) (s : Cpu) (d : Nat) : (S2 a s).stack d = s.stack d := by
  rw [S2, stack_145, S1_stack]
private theorem S2_scratch (a : Call) (s : Cpu) : (S2 a s).scratch = s.scratch := by
  rw [S2, scratch_145, S1_scratch]

private theorem S3_pc (a : Call) (s : Cpu) : (S3 a s).pc = 0x1e6 := by
  rw [S3]; exact pc_194 a (S2 a s)
private theorem S3_ok (a : Call) (s : Cpu) : (S3 a s).ok = (S2 a s).ok := by
  rw [S3]; exact ok_194 a (S2 a s)
private theorem S3_ret (a : Call) (s : Cpu) : (S3 a s).returned = s.returned := by
  rw [S3, ret_194, S2_ret]
private theorem S3_rbp (a : Call) (s : Cpu) : (S3 a s).r .rbp = s.r .rbp := by
  rw [S3, rbp_194, S2_rbp]
private theorem S3_rsp (a : Call) (s : Cpu) : (S3 a s).r .rsp = s.r .rsp := by
  rw [S3, rsp_194, S2_rsp]
private theorem S3_rbx (a : Call) (s : Cpu) : (S3 a s).r .rbx = s.r .rbx := by
  rw [S3, rbx_194, S2_rbx]
private theorem S3_stack (a : Call) (s : Cpu) (d : Nat) : (S3 a s).stack d = s.stack d := by
  rw [S3, stack_194, S2_stack]
private theorem S3_scratch (a : Call) (s : Cpu) : (S3 a s).scratch = s.scratch := by
  rw [S3, scratch_194, S2_scratch]
private theorem S3_lo (a : Call) (s : Cpu) : (S3 a s).r .r12 = (result (S3 a s) .tiny).lo := by
  rw [S3]; exact lo_194 a (S2 a s)
private theorem S3_hi (a : Call) (s : Cpu) : (S3 a s).r .r8 = (result (S3 a s) .tiny).hi := by
  rw [S3]; exact hi_194 a (S2 a s)

private theorem S4_eq (a : Call) (s : Cpu) : S4 a s = compact (tinyInc a (S3 a s)) := by
  rw [S4]; exact tick_1e6_eq a (S3 a s)

private theorem S4_ok_true {a : Call} {s : Cpu} (hok : (S3 a s).ok = true)
    (h8 : inFrame a (S3 a s) 0x08 = true) (hsome : ((S3 a s).stack (48+0x08)).isSome = true) :
    (S4 a s).ok = true := by
  rw [S4_eq, compact_ok, inc_ok]
  simp [hok, h8, hsome]

private theorem S4_stack_other (a : Call) (s : Cpu) (d : Nat) (hmod : d % 8 = 0) (hle : d ≤ 272) (hd : d ≠ 56) :
    (S4 a s).stack d = (S3 a s).stack d := by
  rw [S4_eq, (compact_preserves _ d hmod hle).2, inc_stack]
  simp [beq_iff_eq, hd]


private theorem S4_r12 (a : Call) (s : Cpu) : (S4 a s).r .r12 = (S3 a s).r .r12 := by
  rw [S4_eq, (compact_preserves _ 0 (by omega) (by omega)).1, inc_r12]
private theorem S4_r8 (a : Call) (s : Cpu) : (S4 a s).r .r8 = (S3 a s).r .r8 := by
  rw [S4_eq, (compact_preserves _ 0 (by omega) (by omega)).1, inc_r8]
private theorem S4_rbx (a : Call) (s : Cpu) : (S4 a s).r .rbx = (S3 a s).r .rbx := by
  rw [S4_eq, (compact_preserves _ 0 (by omega) (by omega)).1, inc_rbx]
private theorem S4_rsp (a : Call) (s : Cpu) : (S4 a s).r .rsp = (S3 a s).r .rsp := by
  rw [S4_eq, (compact_preserves _ 0 (by omega) (by omega)).1, inc_rsp]
private theorem S4_rbp (a : Call) (s : Cpu) : (S4 a s).r .rbp = (S3 a s).r .rbp := by
  rw [S4_eq, (compact_preserves _ 0 (by omega) (by omega)).1, inc_rbp]
private theorem S4_ret (a : Call) (s : Cpu) : (S4 a s).returned = (S3 a s).returned := by
  rw [S4_eq, compact_ret, inc_ret]
private theorem S4_scratch (a : Call) (s : Cpu) : (S4 a s).scratch = (S3 a s).scratch := by
  rw [S4_eq, compact_scratch, inc_scratch]
private theorem S4_pc (a : Call) (s : Cpu) : (S4 a s).pc = 0x131 := by
  rw [S4_eq, compact_pc, inc_pc]
private theorem S4_idx (a : Call) (s : Cpu) : (S4 a s).stack (48+0x08) = some ((S3 a s).slot 0x08 + 1) := by
  rw [S4_eq, (compact_preserves _ 56 (by decide) (by decide)).2]
  rw [inc_stack]
  simp

private theorem S3_inFrame (a : Call) (s : Cpu) (d : Nat) :
    inFrame a (S3 a s) d = inFrame a s d := by
  simp [inFrame, S3_rbp, S3_rsp]

private theorem S1_slot (a : Call) (s : Cpu) (off : Nat) : (S1 a s).slot off = s.slot off := by rfl
private theorem S2_slot (a : Call) (s : Cpu) (off : Nat) : (S2 a s).slot off = s.slot off := by
  rw [Cpu.slot, Cpu.slot, S2_stack]
private theorem S3_slot (a : Call) (s : Cpu) (off : Nat) : (S3 a s).slot off = s.slot off := by
  rw [Cpu.slot, Cpu.slot, S3_stack]

private theorem tiny_iter (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {v : Planes}
    (hv : a.valid = true) (hm : 0 < a.m) (small : a.m ≤ 3)
    (hs : TinyAt a s i v) (hin : i < a.n) :
    ∃ u nv, TinyAt a u (i+1) nv ∧
      Trail a 4 s u [⟨⟨a.x, v⟩, a.y.getD i 0, bits zero, nv, none⟩] := by
  have hext := MemoryRules.extent laws hv
  have hlen : a.x.length = a.m := hext.1
  have hlenY : a.y.length = a.n := hext.2.1
  let b := a.y.getD i 0
  have hiY : i < a.y.length := by rw [hlenY]; exact hin
  have hy : a.y[i]? = some b := by
    dsimp only [b]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiY]
    simp
  -- s1
  let s1 := S1 a s
  have ht1 : tick a 0x131 s = s1 := by
    show tick a 0x131 s = tiny131 a s 0x145
    exact tick_131_go laws hv hs hin
  have hok1 : s1.ok = true := by
    change (tiny131 a s 0x145).ok = true
    rw [tiny131_ok]
    have hc8 : (inFrame a s 0x08 && (s.stack (48+0x08)).isSome) = true := by
      rw [Bool.and_eq_true]
      exact ⟨frame_inFrame hs.toFrame 8 (by omega) (by omega) (by decide), has_some hs.idx⟩
    have hcb8 : (inFrame a s 0xb8 && (s.stack (48+0xb8)).isSome) = true := by
      rw [Bool.and_eq_true]
      exact ⟨frame_inFrame hs.toFrame 0xb8 (by omega) (by omega) (by decide), has_some hs.n⟩
    rw [hc8, hcb8]
    simp [hs.ok]
  have hlive1 : s1.returned = none := by rw [S1_ret, hs.live]
  have adv1 : advance a s = some s1 := by
    simp [advance, hs.pc, hs.ok, hs.live, ht1, hok1]
  -- s2
  let s2 := S2 a s
  have ht2 : tick a 0x145 s1 = s2 := rfl
  have hf68 : inFrame a s1 0x68 = true := by
    rw [S1_inFrame]; exact frame_inFrame hs.toFrame 0x68 (by omega) (by omega) (by decide)
  have hs68 : (s1.stack (48+0x68)).isSome = true := by
    rw [S1_stack]; exact has_some hs.yptr
  have hs08 : (s1.stack (48+0x08)).isSome = true := by
    rw [S1_stack]; exact has_some hs.idx
  have hs20 : (s1.stack (48+0x20)).isSome = true := by
    rw [S1_stack]; exact has_some hs.p0
  have hs18 : (s1.stack (48+0x18)).isSome = true := by
    rw [S1_stack]; exact has_some hs.p1
  have hs10 : (s1.stack (48+0x10)).isSome = true := by
    rw [S1_stack]; exact has_some hs.p2
  have e68 : s1.slot 0x68 = a.yptr := by rw [S1_slot]; exact hs.yptr.val
  have e08 : s1.slot 0x08 = w i := by rw [S1_slot]; exact hs.idx.val
  have hload_eq : loadHeap a s1 (s1.slot 0x68 + s1.slot 0x08) true = some (byteW b) := by
    rw [e68, e08]; exact MemoryRules.readY laws hv s1 hy
  have hload : (loadHeap a s1 (s1.slot 0x68 + s1.slot 0x08) true).isSome = true := by
    rw [hload_eq]; rfl
  have hok2 : s2.ok = true := by
    change (tick a 0x145 (S1 a s)).ok = true
    exact ok_145_true a s1 hok1 hf68 hs68 hs08 hs20 hs18 hs10 hload
  have hmask : (s2).r .r9 = maskWord (byteW (a.x.getD 0 0)) (byteW (a.x.getD (a.m/2) 0))
      (byteW (a.x.getD (a.m-1) 0)) (byteW b) := by
    change (tick a 0x145 (S1 a s)).r .r9 = _
    rw [mask_145]
    rw [show (S1 a s).slot 0x20 = byteW (a.x.getD 0 0) from by rw [S1_slot]; exact hs.p0.val,
        show (S1 a s).slot 0x18 = byteW (a.x.getD (a.m/2) 0) from by rw [S1_slot]; exact hs.p1.val,
        show (S1 a s).slot 0x10 = byteW (a.x.getD (a.m-1) 0) from by rw [S1_slot]; exact hs.p2.val,
        hload_eq]
    rfl
  have hmaskLive : (s2).r .r9 &&& keep a.x.length = eqMask a.x b &&& keep a.x.length := by
    rw [hmask]
    simpa [hlen] using mask_live a hm hlen small b
  have hfit : fits (operands s2 .tiny) ⟨a.x, v⟩ b (bits zero) = true := by
    apply fits_tiny
    · change (tick a 0x145 (S1 a s)).r .r12 = v.lo
      rw [r12_145, S1_r12]; exact hs.lo
    · change (tick a 0x145 (S1 a s)).r .r8 = v.hi
      rw [r8_145, S1_r8]; exact hs.hi
    · rw [hlen]; omega
    · exact hmaskLive
  have hlive2 : s2.returned = none := by
    change (tick a 0x145 (S1 a s)).returned = none
    rw [ret_145, S1_ret, hs.live]
  -- s3
  let s3 := S3 a s
  let nv := result s3 .tiny
  have ht3 : tick a 0x194 s2 = s3 := rfl
  have hok3 : s3.ok = true := by rw [S3_ok]; exact hok2
  have hlive3 : s3.returned = none := by rw [S3_ret, hs.live]
  have adv2 : advance a s1 = some s2 := by
    have hpc1 : s1.pc = 0x145 := S1_pc a s
    simp [advance, hpc1, hok1, hlive1, ht2, hok2]
  have adv3 : advance a s2 = some s3 := by
    have hpc2 : s2.pc = 0x194 := S2_pc a s
    simp [advance, hpc2, hok2, hlive2, ht3, hok3]
  -- s4
  let s4 := S4 a s
  have ht4 : tick a 0x1e6 s3 = s4 := rfl
  have hf8s3 : inFrame a s3 0x08 = true := by
    rw [S3_inFrame]; exact frame_inFrame hs.toFrame 8 (by omega) (by omega) (by decide)
  have hs8s3 : (s3.stack (48+0x08)).isSome = true := by
    rw [S3_stack]; exact has_some hs.idx
  have hok4 : s4.ok = true := by
    change (S4 a s).ok = true
    exact S4_ok_true hok3 hf8s3 hs8s3
  have adv4 : advance a s3 = some s4 := by
    have hpc3 : s3.pc = 0x1e6 := S3_pc a s
    simp [advance, hpc3, hok3, hlive3, ht4, hok4]
  -- trail
  have q1 : Trail a 1 s s1 [] := Trail.quiet (by rw [hs.pc]; rfl) adv1
  have q2 : Trail a 1 s1 s2 [] := Trail.quiet (by rw [show s1.pc = 0x145 from S1_pc a s]; rfl) adv2
  have q3 : Trail a 1 s2 s3 [⟨⟨a.x, v⟩, b, bits zero, nv, none⟩] := by
    apply Trail.hit .tiny ⟨a.x, v⟩ b (bits zero)
    · exact S2_pc a s
    · exact hfit
    · exact adv3
  have q4 : Trail a 1 s3 s4 [] := Trail.quiet (by rw [show s3.pc = 0x1e6 from S3_pc a s]; rfl) adv4
  have htrail : Trail a 4 s s4 [⟨⟨a.x, v⟩, b, bits zero, nv, none⟩] := by
    have h := (q1.cat q2).cat q3
    have h' := h.cat q4
    simpa using h'
  -- frame s1
  have hframe1 : Frame a s1 := by
    apply frame_of_eqs (s := s)
      (hok := by rw [hok1, hs.ok])
      (hret := S1_ret a s)
      (hrsp := S1_rsp a s)
      (hrbp := S1_rbp a s)
      (hst := fun d _ _ _ => S1_stack a s d)
      (hscr := S1_scratch a s)
    exact hs.toFrame
  have hframe2 : Frame a s2 := by
    apply frame_of_eqs (s := s)
      (hok := by rw [hok2, hs.ok])
      (hret := S2_ret a s)
      (hrsp := S2_rsp a s)
      (hrbp := S2_rbp a s)
      (hst := fun d _ _ _ => S2_stack a s d)
      (hscr := S2_scratch a s)
    exact hs.toFrame
  have hframe3 : Frame a s3 := by
    apply frame_of_eqs (s := s2)
      (hok := S3_ok a s)
      (hret := by rw [S3_ret, S2_ret])
      (hrsp := by rw [S3_rsp, S2_rsp])
      (hrbp := by rw [S3_rbp, S2_rbp])
      (hst := fun d _ _ _ => by rw [S3_stack, S2_stack])
      (hscr := by rw [S3_scratch, S2_scratch])
    exact hframe2
  have hframe4 : Frame a s4 := by
    apply frame_of_eqs (s := s3)
      (hok := by rw [hok4, hok3])
      (hret := S4_ret a s)
      (hrsp := S4_rsp a s)
      (hrbp := S4_rbp a s)
      (hst := fun d hm hl hd => S4_stack_other a s d hm hl hd)
      (hscr := S4_scratch a s)
    exact hframe3
  -- TinyAt s4
  have hdst : Has s4 0x78 a.base := by
    show (S4 a s).stack 168 = some a.base
    rw [S4_stack_other _ _ 168 (by decide) (by omega) (by decide), S3_stack]
    exact hs.dst
  have hxptr : (S4 a s).r .rbx = a.xptr := by
    rw [S4_rbx, S3_rbx]; exact hs.xptr
  have hidx : Has s4 0x08 (w (i+1)) := by
    show (S4 a s).stack (48+0x08) = some (w (i+1))
    rw [S4_idx, S3_slot, hs.idx.val, w_succ]
  have hlo : (S4 a s).r .r12 = nv.lo := by
    rw [S4_r12, S3_lo]
  have hhi : (S4 a s).r .r8 = nv.hi := by
    rw [S4_r8, S3_hi]
  have hp0 : Has s4 0x20 (byteW (a.x.getD 0 0)) := by
    show (S4 a s).stack 80 = some (byteW (a.x.getD 0 0))
    rw [S4_stack_other _ _ 80 (by decide) (by omega) (by decide), S3_stack]
    exact hs.p0
  have hp1 : Has s4 0x18 (byteW (a.x.getD (a.m/2) 0)) := by
    show (S4 a s).stack 72 = some (byteW (a.x.getD (a.m/2) 0))
    rw [S4_stack_other _ _ 72 (by decide) (by omega) (by decide), S3_stack]
    exact hs.p1
  have hp2 : Has s4 0x10 (byteW (a.x.getD (a.m-1) 0)) := by
    show (S4 a s).stack 64 = some (byteW (a.x.getD (a.m-1) 0))
    rw [S4_stack_other _ _ 64 (by decide) (by omega) (by decide), S3_stack]
    exact hs.p2
  have hpc4 : (S4 a s).pc = 0x131 := S4_pc a s
  refine ⟨s4, nv, ?_, ?_⟩
  · refine ⟨hframe4, hdst, hxptr, hpc4, hidx, hlo, hhi, hp0, hp1, hp2⟩
  · exact htrail



private theorem entryTiny (laws : MemoryRules) {a : Call} {s : Cpu}
    (hv : a.valid = true) (hm : 0 < a.m) (small : a.m ≤ 3) (hs : Start a s) :
    TinyAt a (tick a 0x0f2 s) 0 ⟨0, BitVec.allOnes 64⟩ := by
  have hext := MemoryRules.extent laws hv
  have hlenx : a.x.length = a.m := hext.1
  have hn64 : a.m < 2^64 := by have := hext.2.2.2; omega
  have h0 : 0 < a.x.length := by omega
  have h1 : a.m/2 < a.x.length := by omega
  have h2 : a.m-1 < a.x.length := by omega
  have hidx0 : a.x[0]? = some (a.x.getD 0 0) := by
    rw [List.getElem?_eq_getElem h0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0]
    simp
  have hidx1 : a.x[a.m/2]? = some (a.x.getD (a.m/2) 0) := by
    rw [List.getElem?_eq_getElem h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    simp
  have hidx2 : a.x[a.m-1]? = some (a.x.getD (a.m-1) 0) := by
    rw [List.getElem?_eq_getElem h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    simp
  have hx0eq : loadHeap a s (s.r .rbx) true = some (byteW (a.x.getD 0 0)) := by
    rw [hs.xptr]
    simpa [w] using MemoryRules.readX laws hv s hidx0
  have hx1eq : loadHeap a s (s.r .rbx + w (a.m/2)) true = some (byteW (a.x.getD (a.m/2) 0)) := by
    rw [hs.xptr]
    simpa using MemoryRules.readX laws hv s hidx1
  have hx2eq : loadHeap a s (s.r .rbx + w (a.m-1)) true = some (byteW (a.x.getD (a.m-1) 0)) := by
    rw [hs.xptr]
    simpa using MemoryRules.readX laws hv s hidx2
  have hx0 : (loadHeap a s (s.r .rbx) true).isSome = true := by rw [hx0eq]; rfl
  have hx1 : (loadHeap a s (s.r .rbx + w (a.m/2)) true).isSome = true := by rw [hx1eq]; rfl
  have hx2 : (loadHeap a s (s.r .rbx + w (a.m-1)) true).isSome = true := by rw [hx2eq]; rfl
  have hokf2 : (tick a 0x0f2 s).ok = true := by
    apply ok_0f2_true a s hs.ok hn64 hs.m.val hs.prev.val
    · exact frame_inFrame hs.toFrame 0x98 (by omega) (by omega) (by decide)
    · exact has_some hs.m
    · exact has_some hs.prev
    · exact hx0
    · exact hx1
    · exact hx2
  have hframe : Frame a (tick a 0x0f2 s) := by
    refine ⟨hokf2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hs.live
    · exact hs.sp
    · exact hs.bp
    · exact hs.bx
    · exact hs.r12
    · exact hs.r13
    · exact hs.r14
    · exact hs.r15
    · exact hs.rbp
    · exact hs.size
    · exact hs.m
    · exact hs.n
    · exact hs.prev
    · exact hs.whole
    · exact hs.count
    · exact hs.base
    · exact hs.yptr
  refine ⟨hframe, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hs.dst
  · exact hs.xptr
  · rfl
  · show (tick a 0x0f2 s).stack (48+0x08) = some (w 0)
    rw [show (tick a 0x0f2 s).stack (48+0x08) = some 0 from rfl]
    rfl
  · rfl
  · rfl
  · show (tick a 0x0f2 s).stack (48+0x20) = some (byteW (a.x.getD 0 0))
    rw [show (tick a 0x0f2 s).stack (48+0x20) =
      some ((loadHeap a s (s.r .rbx) true).getD 0) from rfl, hx0eq]
    simp
  · show (tick a 0x0f2 s).stack (48+0x18) = some (byteW (a.x.getD (a.m/2) 0))
    rw [show (tick a 0x0f2 s).stack (48+0x18) =
      some ((loadHeap a s (s.r .rbx + ((s.stack (48+0x98)).getD 0 >>> 1)) true).getD 0) from rfl]
    rw [show (s.stack (48+0x98)).getD 0 = w a.m from hs.m.val,
        show (w a.m) >>> 1 = w (a.m/2) from w_shr1 hn64, hx1eq]
    simp
  · show (tick a 0x0f2 s).stack (48+0x10) = some (byteW (a.x.getD (a.m-1) 0))
    rw [show (tick a 0x0f2 s).stack (48+0x10) =
      some ((loadHeap a s (s.r .rbx + (s.stack (48+0xd8)).getD 0) true).getD 0) from rfl]
    rw [show (s.stack (48+0xd8)).getD 0 = w (a.m-1) from hs.prev.val, hx2eq]
    simp



private theorem tiny131_ok_true {a : Call} {s : Cpu} {i : Nat} {v : Planes} (next : Nat)
    (hs : TinyAt a s i v) : (tiny131 a s next).ok = true := by
  rw [tiny131_ok]
  have hc8 : (inFrame a s 0x08 && (s.stack (48+0x08)).isSome) = true := by
    rw [Bool.and_eq_true]
    exact ⟨frame_inFrame hs.toFrame 8 (by omega) (by omega) (by decide), has_some hs.idx⟩
  have hcb8 : (inFrame a s 0xb8 && (s.stack (48+0xb8)).isSome) = true := by
    rw [Bool.and_eq_true]
    exact ⟨frame_inFrame hs.toFrame 0xb8 (by omega) (by omega) (by decide), has_some hs.n⟩
  rw [hc8, hcb8]
  simp [hs.ok]

private theorem seed_one {x : Bytes} (hpos : 0 < x.length) (hle : x.length ≤ 64) :
    seed x = [⟨x, NobleByteLev.Blocks.initial⟩] := by
  unfold seed
  have hdiv : (x.length + 63)/64 = 1 := by omega
  rw [hdiv]
  have hne : x ≠ [] := by intro h; subst h; simp at hpos
  simp [NobleByteLev.Blocks.splitRow, hne, List.take_of_length_le hle]

private theorem tiny_loop (laws : MemoryRules) {a : Call}
    (hv : a.valid = true) (hm : 0 < a.m) (small : a.m ≤ 3) :
    ∀ (ys : List UInt8) (s : Cpu) (i : Nat) (v : Planes),
      a.y.drop i = ys → i + ys.length = a.n → TinyAt a s i v →
      ∃ t nv ts, Trail a (4 * ys.length) s t ts ∧
        Batch ys [⟨a.x, v⟩] [⟨a.x, nv⟩] ts ∧ TinyAt a t a.n nv := by
  intro ys
  induction ys with
  | nil =>
    intro s i v hdrop hlen hs
    refine ⟨s, v, [], Trail.nil s, Batch.nil _, ?_⟩
    have hlen0 : i = a.n := by simpa using hlen
    rw [← hlen0]
    exact hs
  | cons b bs ih =>
    intro s i v hdrop hlen hs
    have hlen' : i < a.n := by simp at hlen; omega
    have hb : a.y[i]? = some b := by
      have h := congrArg List.head? hdrop
      simpa [List.head?_drop] using h
    have hiY : i < a.y.length := by
      rw [(MemoryRules.extent laws hv).2.1]; exact hlen'
    have hgetD : a.y.getD i 0 = b := by
      rw [List.getD_eq_getElem?_getD, hb]; rfl
    have hgetD2 : a.y[i]?.getD 0 = b := by
      rw [← List.getD_eq_getElem?_getD]; exact hgetD
    obtain ⟨u, nv, htu, htrail⟩ := tiny_iter laws hv hm small hs hlen'
    have htrail' : Trail a 4 s u [⟨⟨a.x, v⟩, b, bits zero, nv, none⟩] := by
      simpa [hgetD2] using htrail
    have hdrop' : a.y.drop (i+1) = bs := by
      have h := congrArg (fun l => l.drop 1) hdrop
      simpa [List.drop_drop, Nat.add_comm] using h
    have hlen'' : i + 1 + bs.length = a.n := by simp at hlen; omega
    obtain ⟨t, nv2, ts, htrail2, hbatch2, ht⟩ := ih u (i+1) nv hdrop' hlen'' htu
    refine ⟨t, nv2, ⟨⟨a.x, v⟩, b, bits zero, nv, none⟩ :: ts, ?_, ?_, ht⟩
    · have hc := htrail'.cat htrail2
      simpa [Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hc
    · exact Batch.cons (Line.last (r := ⟨a.x, v⟩) (v := nv) (e := bits zero) (out := none)) hbatch2



theorem tinyRows (laws : MemoryRules) {a : Call} {s : Cpu}
    (hv : a.valid = true) (hm : 0 < a.m) (small : a.m ≤ 3) (hs : Start a s) : Produced a s := by
  let v0 : Planes := ⟨0, BitVec.allOnes 64⟩
  have hu : TinyAt a (tick a 0x0f2 s) 0 v0 := by
    have h := entryTiny laws hv hm small hs
    simpa [v0] using h
  have hpc0 : s.pc = 0x0f2 := by
    rw [hs.pc]; simp [small]
  have adv0 : advance a s = some (tick a 0x0f2 s) := by
    simp [advance, hpc0, hs.ok, hs.live, hu.ok]
  have q0 : Trail a 1 s (tick a 0x0f2 s) [] := Trail.quiet (by rw [hpc0]; rfl) adv0
  have hlenY : a.y.length = a.n := (MemoryRules.extent laws hv).2.1
  obtain ⟨t, nv, ts, htrail, hbatch, ht⟩ :=
    tiny_loop laws hv hm small a.y (tick a 0x0f2 s) 0 v0 rfl (by rw [hlenY]; omega) hu
  have ht1 : tick a 0x131 t = tiny131 a t 0x1f6 := tick_131_exit ht rfl
  let s5 : Cpu := tiny131 a t 0x1f6
  have hok5 : s5.ok = true := tiny131_ok_true 0x1f6 ht
  have hlive5 : s5.returned = none := by rw [tiny131_ret]; exact ht.live
  have adv5 : advance a t = some s5 := by
    have hpc : t.pc = 0x131 := ht.pc
    simp [advance, hpc, ht.ok, ht.live, ht1, hok5, s5]
  have q5 : Trail a 1 t s5 [] := Trail.quiet (by rw [ht.pc]; rfl) adv5
  have hframe5 : Frame a s5 := by
    apply frame_of_eqs (s := t)
      (hok := by rw [hok5, ht.ok])
      (hret := tiny131_ret a t 0x1f6)
      (hrsp := tiny131_rsp a t 0x1f6)
      (hrbp := tiny131_rbp a t 0x1f6)
      (hst := fun d _ _ _ => tiny131_stack a t 0x1f6 d)
      (hscr := tiny131_scratch a t 0x1f6)
    exact ht.toFrame
  have hdst5 : Has s5 0x78 a.base := by
    show s5.stack (48+0x78) = some a.base
    rw [tiny131_stack]
    exact ht.dst
  have hchunk0 : a.column 0 = a.x := by
    unfold Call.column
    rw [Nat.mul_zero, List.drop_zero,
      List.take_of_length_le (by rw [(MemoryRules.extent laws hv).1]; omega)]
  have hblocks1 : a.blocks = 1 := by unfold Call.blocks; omega
  have hshape : Shape a [⟨a.x, nv⟩] := by
    refine ⟨by simp [hblocks1], ?_⟩
    intro j r hj
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst r
      exact hchunk0.symm
    | succ j =>
      simp only [List.getElem?_cons_succ, List.getElem?_nil] at hj
      cases hj
  have hr12 : s5.r .r12 = nv.lo := by rw [tiny131_r12, ht.lo]
  have hr8 : s5.r .r8 = nv.hi := by rw [tiny131_r8, ht.hi]
  have hsite : (s5.pc = 0x1f6 ∧ s5.r .r12 = nv.lo ∧ s5.r .r8 = nv.hi) ∨
      (s5.pc = 0x5db ∧ s5.r .r14 = nv.lo ∧ s5.r .r9 = nv.hi) :=
    Or.inl ⟨rfl, hr12, hr8⟩
  obtain ⟨t6, gap6, final6⟩ := finish_one laws hv hm hframe5 hdst5 hshape hsite
  have hseed : seed a.x = [⟨a.x, v0⟩] := by
    apply seed_one
    · rw [(MemoryRules.extent laws hv).1]; exact hm
    · rw [(MemoryRules.extent laws hv).1]; omega
  have hbatch' : Batch a.y (seed a.x) [⟨a.x, nv⟩] ts := by
    rw [hseed]; exact hbatch
  have htrailAll : Trail a (1 + 4*a.n + 1 + 1) s t6 ts := by
    have h1 := q0.cat htrail
    have h2 := h1.cat q5
    have h3 := h2.cat gap6
    simpa [hlenY, List.append_nil] using h3
  have hrow : 1 + 4*a.n + 1 + 1 ≤ rowBound a := by
    simp [rowBound, hblocks1]
    omega
  exact ⟨t6, [⟨a.x, nv⟩], ts, htrailAll.mono hrow, hbatch', final6⟩


end NobleByteLev.Blocks.Native
