import NobleBlocksCuts

set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)

set_option maxRecDepth 12000
set_option maxHeartbeats 2200000

/-! For 65..128 columns both words stay in registers or spills.
The profile does not change until the row pair is committed at 0x775. -/
private structure Loop (a : Call) (s : Cpu) (i : Nat) (v0 v1 : Planes) : Prop extends Frame a s where
  dst : Has s 0x78 a.base
  pitch : Has s 0x48 (w a.pitch)
  high : Has s 0x58 (a.base + w (16*a.pitch))
  cnt : Has s 0x30 (w i)
  slot8 : Has s 0x08 v1.lo
  vr15 : s.r .r15 = v0.lo
  vr8 : s.r .r8 = v0.hi
  vr9 : s.r .r9 = v1.hi

private theorem byteW_toNat (b : UInt8) : (byteW b).toNat = b.toNat := by
  unfold byteW
  rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec]
  have hb : b.toNat < 2^8 := b.toNat_lt
  rw [Nat.mod_eq_of_lt (by omega)]

private theorem byteW_and15 (b : UInt8) : (byteW b &&& (15 : W)) = w (b.toNat % 16) := by
  apply BitVec.eq_of_toNat_eq
  unfold byteW
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, UInt8.toNat_toBitVec, BitVec.toNat_ofNat]
  rw [show (15 : W).toNat = 15 from rfl, show (15:Nat) = 2^4 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, show (2:Nat)^4 = 16 by decide]
  have hb : b.toNat < 256 := by have := b.toNat_lt; omega
  have hb64 : b.toNat < 2^64 := by omega
  have h16 : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have h16_64 : b.toNat % 16 < 2^64 := by omega
  simp only [Nat.mod_eq_of_lt hb64, Nat.mod_eq_of_lt h16_64]

private theorem byteW_and15_shift (b : UInt8) :
    ((byteW b &&& (15 : W)) <<< 4) = w (16 * (b.toNat % 16)) := by
  rw [byteW_and15]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h16 : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  have hx : b.toNat % 16 < 2^64 := by omega
  have hx2 : 16 * (b.toNat % 16) < 2^64 := by omega
  simp only [Nat.shiftLeft_eq, show (2:Nat)^4 = 16 by decide,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx2]
  omega

private theorem testBit_15 (i : Nat) : (15 : Nat).testBit i = decide (i < 4) := by
  rw [show (15:Nat) = 2^4 - 1 by decide, Nat.testBit_two_pow_sub_one]

private theorem nat_and_240 (x : Nat) (hx : x < 256) : x &&& 240 = 16 * (x / 16) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  rw [show (240:Nat) = 2^4 * 15 by decide, Nat.testBit_two_pow_mul]
  rw [show (16:Nat) = 2^4 by decide, Nat.testBit_two_pow_mul]
  by_cases h4 : 4 ≤ k
  · simp only [h4, decide_true, Bool.true_and]
    rw [testBit_15 (k - 4)]
    have hdiv := Nat.testBit_div_two_pow (x := x) (n := 4) (i := k - 4)
    rw [show k - 4 + 4 = k by omega] at hdiv
    rw [← hdiv]
    by_cases h8 : k - 4 < 4
    · simp [h8]
    · have hlt : (x / 16).testBit (k - 4) = false := by
        apply Nat.testBit_lt_two_pow
        have hq : x / 16 < 16 := by
          rw [Nat.div_lt_iff_lt_mul (by decide), show 16*16 = 256 by decide]
          exact hx
        have hp : (16 : Nat) = 2^4 := by decide
        rw [hp] at hq
        have hk4 : 4 ≤ k - 4 := by omega
        exact Nat.lt_of_lt_of_le hq (Nat.pow_le_pow_right (by decide) hk4)
      have h15 : (15 : Nat).testBit (k - 4) = false := by
        rw [testBit_15]; simp [h8]
      rw [hlt]
      simp [h8]
  · have hk : ¬ 4 ≤ k := by omega
    simp [hk]

private theorem byteW_and240 (b : UInt8) : (byteW b &&& (240 : W)) = w (16 * (b.toNat / 16)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, byteW_toNat, BitVec.toNat_ofNat]
  have h240 : (240 : W).toNat = 240 := rfl
  rw [h240, nat_and_240 b.toNat (by have := b.toNat_lt; omega)]
  have hq : b.toNat / 16 < 16 := by
    rw [Nat.div_lt_iff_lt_mul (by decide), show 16*16 = 256 by decide]
    have := b.toNat_lt; omega
  have hx : 16 * (b.toNat / 16) < 2^64 := by omega
  simp only [Nat.mod_eq_of_lt hx]

private theorem w_add (x y : Nat) : w x + w y = w (x + y) := by
  unfold w
  exact (BitVec.ofNat_add x y).symm

private theorem blocks2 (a : Call) (hm : 65 ≤ a.m) (hM : a.m ≤ 128) : a.blocks = 2 := by
  unfold Call.blocks; omega

private theorem pitch16 (a : Call) (hm : 65 ≤ a.m) (hM : a.m ≤ 128) : a.pitch = 16 := by
  unfold Call.pitch
  rw [ite_eq_right (by omega), blocks2 a hm hM]

private def cmpState (s : Cpu) (a : Call) (next : Nat) : Cpu :=
  {s with
    pc := next
    r := updateReg (updateReg s.r .rax (s.slot 0x30)) .rcx (s.slot 0xb8)
    ok := s.ok && (inFrame a s 0x30 && (s.stack (48+0x30)).isSome) &&
      (inFrame a s 0xb8 && (s.stack (48+0xb8)).isSome) && true
    flags := some (flagsOfSub (s.slot 0x30) (s.slot 0xb8))}

private def headCond (s : Cpu) : Bool :=
  evalCond .uge (flagsOfSub (s.slot 0x30) (s.slot 0xb8))

private def shrink (s : Cpu) (pc : Nat) : Cpu := if s.pc ≤ pc then compact s else s

private theorem tick61d (a : Call) (s : Cpu) :
    tick a 0x61d s =
      shrink (if headCond s then cmpState s a 0x775 else cmpState s a 0x631) 0x61d := by rfl

private def ready (a : Call) (s : Cpu) (d : Nat) := inFrame a s d && (s.stack (48+d)).isSome

private def yb631 (a : Call) (s : Cpu) : W := (loadHeap a s (s.slot 0x68 + s.slot 0x30) true).getD 0

private def lo0 (a : Call) (s : Cpu) (x : W) := loadHeap a s (s.slot 0x50 + ((x &&& 15) <<< 4)) false

private def hi0 (a : Call) (s : Cpu) (x : W) := loadHeap a s (s.slot 0x58 + (x &&& 0xf0)) false

private theorem ok631 (a : Call) (s : Cpu) :
    (tick a 0x631 s).ok = (s.ok && ready a s 0x68 && ready a s 0x30 &&
      (loadHeap a s (s.slot 0x68 + s.slot 0x30) true).isSome &&
      ready a s 0x50 && ready a s 0x58 && (lo0 a s (yb631 a s)).isSome &&
      (hi0 a s (yb631 a s)).isSome) := by rfl

private theorem ok671 (a : Call) (s : Cpu) :
    (tick a 0x671 s).ok =
      (s.ok && inFrame a s 0x10 && inFrame a s 0x18 && inFrame a s 0x20 && inFrame a s 0x28) := by rfl

private theorem ok6e1 (a : Call) (s : Cpu) :
    (tick a 0x6e1 s).ok =
      (s.ok && (loadHeap a s (s.r .r13 + 8) false).isSome &&
        (loadHeap a s (s.r .r14 + 8) false).isSome) := by rfl

private theorem ok6ef (a : Call) (s : Cpu) :
    (tick a 0x6ef s).ok =
      (s.ok && ready a s 0x08 && ready a s 0x10 && ready a s 0x18 && ready a s 0x20 &&
        ready a s 0x28 && inFrame a s 0x08) := by rfl

private theorem ok765 (a : Call) (s : Cpu) :
    (tick a 0x765 s).ok = (s.ok && ready a s 0x30 && inFrame a s 0x30) := by rfl

private theorem inFrame_of {a : Call} {s : Cpu} {i : Nat} {v0 v1 : Planes}
    (h : Loop a s i v0 v1) (d : Nat) (legal : 8 ≤ d ∧ d ≤ 224 ∧ d % 8 = 0) :
    inFrame a s d = true := by
  simp [inFrame, h.sp, h.bp, legal.1, legal.2.1, legal.2.2]

private theorem readyE {a : Call} {s : Cpu} {i : Nat} {v0 v1 : Planes}
    (h : Loop a s i v0 v1) {off : Nat} {v : W} (val : Has s off v)
    (legal : 8 ≤ off ∧ off ≤ 224 ∧ off % 8 = 0) :
    (inFrame a s off && (s.stack (48+off)).isSome) = true := by
  rw [show s.stack (48+off) = some v from val]
  simp [inFrame, h.sp, h.bp, legal.1, legal.2.1, legal.2.2]

private theorem valid_step {a : Call} {s t : Cpu} {pc : Nat} (hs : Frame a s)
    (atPC : s.pc = pc) (eq : tick a pc s = t) (ok : t.ok = true) : advance a s = some t := by
  simp [advance, atPC, eq, hs.ok, hs.live, ok]

private theorem add_one (i : Nat) : w i + 1 = w (i + 1) := by
  have h : w i + 1 = w i + w 1 := rfl
  rw [h, w_add]

/-! ### Byte-level sequence: the loop body -/

private theorem cond_false {a : Call} {s : Cpu} {i : Nat} {v0 v1 : Planes}
    (laws : MemoryRules) (hv : a.valid = true) (h : Loop a s i v0 v1) (hi : i < a.n) : headCond s = false := by
  have hn2 : a.n < 2^64 := by have hb := (laws.extent hv).2.2.2; omega
  have hw : (w i).toNat = i := by
    unfold w; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  have hn : (w a.n).toNat = a.n := by
    unfold w; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  unfold headCond
  rw [h.cnt.val, h.n.val, evalCond, flagsOfSub, hw, hn]
  have : decide (i < a.n) = true := by simp [hi]
  rw [this]; rfl

private theorem cond_true {a : Call} {s : Cpu} {v0 v1 : Planes}
    (laws : MemoryRules) (hv : a.valid = true) (h : Loop a s a.n v0 v1) : headCond s = true := by
  have hn2 : a.n < 2^64 := by have hb := (laws.extent hv).2.2.2; omega
  have hw : (w a.n).toNat = a.n := by
    unfold w; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  unfold headCond
  rw [h.cnt.val, h.n.val, evalCond, flagsOfSub, hw]
  simp

private def duo (a : Call) (u v : Planes) : List Chunk := [⟨a.column 0,u⟩, ⟨a.column 1,v⟩]

private def atLow (a : Call) (b : UInt8) := a.base + w (lowBucket b * a.pitch)
private def atHigh (a : Call) (b : UInt8) := a.base + w (16*a.pitch + highBucket b * a.pitch)

private theorem masks (laws : MemoryRules) {a : Call} {s : Cpu} (hv : a.valid = true)
    (hm : 65 ≤ a.m) (hM : a.m ≤ 128) (lk : Lookup a s.scratch) (b : UInt8) (j : Nat) (hj : j < 2) :
    ∃ l h, loadHeap a s (atLow a b + w (8*j)) false = some l ∧
      loadHeap a s (atHigh a b + w (8*j)) false = some h ∧
      (l &&& h) &&& keep (a.column j).length = eqMask (a.column j) b &&& keep (a.column j).length := by
  obtain ⟨l,h,lo,hi,mask⟩ := lk b j (by rw [blocks2 a hm hM];assumption)
  have low : lowBucket b ≤ 15 := by unfold lowBucket;omega
  have high : highBucket b ≤ 15 := by have := b.toNat_lt;unfold highBucket;omega
  have lim : 528 ≤ a.space := by unfold Call.space;omega
  have hp := pitch16 a hm hM
  refine ⟨l,h,?_,?_,mask⟩
  · rw [atLow,BitVec.add_assoc,w_add,laws.read hv s (by rw [hp];omega)];exact lo
  · rw [atHigh,BitVec.add_assoc,w_add,laws.read hv s (by rw [hp];omega)];exact hi

private theorem readWest (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {v0 v1 : Planes} {b : UInt8}
    (hv : a.valid = true) (hm : 65 ≤ a.m) (hM : a.m ≤ 128)
    (lk : Lookup a s.scratch) (h : Loop a s i v0 v1) (pc : s.pc = 0x631) (hb : a.y[i]? = some b) :
    ∃ t, Gap a 1 s t ∧ Loop a t i v0 v1 ∧ t.scratch = s.scratch ∧ t.pc = 0x671 ∧
      t.r .r13 = atLow a b ∧ t.r .r14 = atHigh a b ∧
      fits (operands t .west) ⟨a.column 0,v0⟩ b (bits zero) = true := by
  have y : loadHeap a s (s.slot 0x68 + s.slot 0x30) true = some (byteW b) := by
    rw [h.yptr.val,h.cnt.val];exact laws.readY hv s hb
  have byb : yb631 a s = byteW b := by rw [yb631,y];rfl
  have low : s.slot 0x50 + ((yb631 a s &&& 15) <<< 4) = atLow a b := by
    rw [h.base.val,byb,byteW_and15_shift,atLow,pitch16 a hm hM,Nat.mul_comm 16];rfl
  have high : s.slot 0x58 + (yb631 a s &&& 0xf0) = atHigh a b := by
    rw [h.high.val,byb,byteW_and240,BitVec.add_assoc,w_add,atHigh,pitch16 a hm hM,
      Nat.mul_comm 16 (b.toNat/16)];rfl
  obtain ⟨l,u,lo,hi,mask⟩ := masks laws hv hm hM lk b 0 (by decide)
  have az (x : W) : x + w (8*0) = x := BitVec.add_zero x
  rw [az] at lo hi
  have lEq : lo0 a s (yb631 a s) = some l := by rw [lo0,low];exact lo
  have hEq : hi0 a s (yb631 a s) = some u := by rw [hi0,high];exact hi
  let t := tick a 0x631 s
  have ok : t.ok = true := by
    unfold t;rw [ok631]
    simp only [ready,h.ok,readyE h h.yptr (by decide),readyE h h.cnt (by decide),y,
      readyE h h.base (by decide),readyE h h.high (by decide),lEq,hEq];rfl
  have v : t.r .r10 = (lo0 a s (yb631 a s)).getD 0 &&& (hi0 a s (yb631 a s)).getD 0 := by rfl
  rw [lEq,hEq] at v
  have fit : (operands t .west).mask = l &&& u := v
  have prev : (operands t .west).prev = v0 := by
    change (⟨s.r .r15,s.r .r8⟩ : Planes) = v0;rw [h.vr15,h.vr8]
  have len := (column_len laws a hv (by omega) (j := 0) (by unfold Call.blocks;omega)).1
  refine ⟨t,.quiet (by rw [pc];rfl) (valid_step h.toFrame pc rfl ok),{h with ok := ok},rfl,rfl,low,high,?_⟩
  simp only [fits,same,len,decide_true,prev,fit,mask,beq_self_eq_true];rfl

private structure West (a : Call) (s : Cpu) (i : Nat) (v0 v1 : Planes) (b : UInt8)
    (v : Planes) (e : W × W) : Prop extends Loop a s i v0 v1 where
  low : s.r .r13 = atLow a b
  highPtr : s.r .r14 = atHigh a b
  edge : Has s 0x18 e.1
  carry : Has s 0x10 e.2
  lo : Has s 0x20 v.lo
  hi : Has s 0x28 v.hi

private theorem hitWest {a : Call} {s : Cpu} {i : Nat} {v0 v1 : Planes} {b : UInt8} (h : Loop a s i v0 v1) (pc : s.pc = 0x671)
    (lo : s.r .r13 = atLow a b) (hi : s.r .r14 = atHigh a b)
    (ok : fits (operands s .west) ⟨a.column 0,v0⟩ b (bits zero) = true) :
    ∃ t v e, Trail a 1 s t [⟨⟨a.column 0,v0⟩,b,bits zero,v,some e⟩] ∧
      West a t i v0 v1 b v e ∧ t.scratch = s.scratch ∧ t.pc = 0x6e1 := by
  let t := tick a 0x671 s
  have good : t.ok = true := by
    unfold t;rw [ok671]
    simp only [h.ok,inFrame_of h 0x10 (by decide),inFrame_of h 0x18 (by decide),
      inFrame_of h 0x20 (by decide),inFrame_of h 0x28 (by decide)];rfl
  have kept : Loop a t i v0 v1 := {h with ok := good}
  refine ⟨t,result t .west,(t.slot 0x18,t.slot 0x10),
    .hit .west _ b (bits zero) pc ok (valid_step h.toFrame pc rfl good),
    ⟨kept,lo,hi,?_,?_,?_,?_⟩,rfl,rfl⟩ <;> unfold Has <;> rfl

private theorem readEast (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {v0 v1 : Planes} {b : UInt8} {v : Planes} {e : W × W}
    (hv : a.valid = true) (hm : 65 ≤ a.m) (hM : a.m ≤ 128)
    (lk : Lookup a s.scratch) (h : West a s i v0 v1 b v e) (pc : s.pc = 0x6e1) :
    ∃ t, Gap a 1 s t ∧ West a t i v0 v1 b v e ∧ t.scratch = s.scratch ∧ t.pc = 0x6ef ∧
      fits (operands t .east) ⟨a.column 1,v1⟩ b e = true := by
  obtain ⟨l,u,lo,hi,mask⟩ := masks laws hv hm hM lk b 1 (by decide)
  have lEq : loadHeap a s (s.r .r13 + 8) false = some l := by rw [h.low]; exact lo
  have hEq : loadHeap a s (s.r .r14 + 8) false = some u := by rw [h.highPtr]; exact hi
  let t := tick a 0x6e1 s
  have good : t.ok = true := by unfold t;rw [ok6e1,h.ok,lEq,hEq];rfl
  have out : t.r .r10 = (loadHeap a s (s.r .r13 + 8) false).getD 0 &&&
      (loadHeap a s (s.r .r14 + 8) false).getD 0 := by rfl
  rw [lEq,hEq] at out
  have eq : (operands t .east).mask = l &&& u := out
  have prev : (operands t .east).prev = v1 := by
    change (⟨s.slot 8,s.r .r9⟩ : Planes) = v1;rw [h.slot8.val,h.vr9]
  have len := (column_len laws a hv (by omega) (j := 1) (by unfold Call.blocks;omega)).1
  have ed : (operands t .east).edge = e.1 := h.edge.val
  have ca : (operands t .east).carry = e.2 := h.carry.val
  refine ⟨t,.quiet (by rw [pc];rfl) (valid_step h.toFrame pc rfl good),{h with ok := good},rfl,rfl,?_⟩
  simp only [fits,same,len,decide_true,prev,eq,mask,ed,ca,beq_self_eq_true];rfl

private theorem slot8_6ef (a : Call) (s : Cpu) : Has (tick a 0x6ef s) 0x08 ((tick a 0x6ef s).slot 0x08) := by
  unfold Has; rfl

private theorem r15_6ef (a : Call) (s : Cpu) : (tick a 0x6ef s).r .r15 = s.slot 0x20 := by rfl

private theorem r8_6ef (a : Call) (s : Cpu) : (tick a 0x6ef s).r .r8 = s.slot 0x28 := by rfl

-- Abstract the post-state before projecting the newly constructed pair.
-- Reducing the spill inside a projection would unfold the entire fragment.
private theorem eastResult {a : Call} {t : Cpu} {i : Nat} {v : Planes} (fr : Frame a t)
    (dst : Has t 0x78 a.base) (pitch : Has t 0x48 (w a.pitch))
    (high : Has t 0x58 (a.base + w (16*a.pitch))) (cnt : Has t 0x30 (w i))
    (slot : Has t 8 (t.slot 8)) (lo : t.r .r15 = v.lo) (hi : t.r .r8 = v.hi) :
    Loop a t i v ⟨t.slot 8,t.r .r9⟩ := ⟨fr,dst,pitch,high,cnt,slot,lo,hi,rfl⟩

private theorem eastLoop {a : Call} {s : Cpu} {i : Nat} {v0 v1 v : Planes} {b : UInt8} {e : W × W}
    (h : West a s i v0 v1 b v e) (ok : (tick a 0x6ef s).ok = true) :
    Loop a (tick a 0x6ef s) i v ⟨(tick a 0x6ef s).slot 0x08,(tick a 0x6ef s).r .r9⟩ := by
  have lo : (tick a 0x6ef s).r .r15 = v.lo := (r15_6ef a s).trans h.lo.val
  have hi : (tick a 0x6ef s).r .r8 = v.hi := (r8_6ef a s).trans h.hi.val
  have fr : Frame a (tick a 0x6ef s) := {h.toFrame with ok := ok}
  exact eastResult fr h.dst h.pitch h.high h.cnt (slot8_6ef a s) lo hi

private theorem hitEast {a : Call} {s : Cpu} {i : Nat} {v0 v1 : Planes} {b : UInt8} {v : Planes} {e : W × W}
    (h : West a s i v0 v1 b v e) (pc : s.pc = 0x6ef)
    (ok : fits (operands s .east) ⟨a.column 1,v1⟩ b e = true) :
    ∃ t u, Trail a 1 s t [⟨⟨a.column 1,v1⟩,b,e,u,none⟩] ∧
      Loop a t i v u ∧ t.scratch = s.scratch ∧ t.pc = 0x765 := by
  let t := tick a 0x6ef s
  have good : t.ok = true := by
    unfold t;rw [ok6ef]
    unfold ready;rw [readyE h.toLoop h.slot8 (by decide),readyE h.toLoop h.edge (by decide),
      readyE h.toLoop h.carry (by decide),readyE h.toLoop h.lo (by decide),readyE h.toLoop h.hi (by decide),
      inFrame_of h.toLoop 8 (by decide),h.ok];rfl
  exact ⟨t,⟨t.slot 0x08,t.r .r9⟩,.hit .east _ b e pc ok (valid_step h.toFrame pc rfl good),
    eastLoop h good,rfl,rfl⟩

private theorem tests {a : Call} {s : Cpu} {i : Nat} {v0 v1 : Planes} {pc : Nat}
    (h : Loop a s i v0 v1) (pos : s.pc = 0x61d) (eq : tick a 0x61d s = cmpState s a pc) :
    ∃ t, Gap a 1 s t ∧ Loop a t i v0 v1 ∧ t.scratch = s.scratch ∧ t.pc = pc := by
  let t := cmpState s a pc
  have ok : t.ok = true := by
    simp only [t,cmpState,h.ok,readyE h h.cnt (by decide),readyE h h.n (by decide)];rfl
  exact ⟨t,.quiet (by rw [pos];rfl) (valid_step h.toFrame pos eq ok),{h with ok := ok},rfl,rfl⟩

private theorem bump {a : Call} {s : Cpu} {i : Nat} {v0 v1 : Planes}
    (h : Loop a s i v0 v1) (pos : s.pc = 0x765) :
    ∃ t, Gap a 1 s t ∧ Loop a t (i+1) v0 v1 ∧ t.scratch = s.scratch ∧ t.pc = 0x61d := by
  let t := tick a 0x765 s
  have ok : t.ok = true := by
    unfold t;rw [ok765];unfold ready;rw [h.ok,readyE h h.cnt (by decide),inFrame_of h 0x30 (by decide)];rfl
  have cnt : Has t 0x30 (s.slot 0x30 + 1) := by unfold Has;rfl
  rw [h.cnt.val,add_one] at cnt
  exact ⟨t,.quiet (by rw [pos];rfl) (valid_step h.toFrame pos rfl ok),
    ⟨{h.toFrame with ok := ok},h.dst,h.pitch,h.high,cnt,h.slot8,h.vr15,h.vr8,h.vr9⟩,rfl,rfl⟩

private theorem stepByte (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {v0 v1 : Planes} {b : UInt8}
    (hv : a.valid = true) (hm : 65 ≤ a.m) (hM : a.m ≤ 128)
    (lk : Lookup a s.scratch) (h : Loop a s i v0 v1) (pc : s.pc = 0x61d)
    (hb : a.y[i]? = some b) (hi : i < a.n) :
    ∃ t v u ts, Trail a 6 s t ts ∧ Loop a t (i+1) v u ∧ Lookup a t.scratch ∧ t.pc = 0x61d ∧
      Line b (bits zero) (duo a v0 v1) (duo a v u) ts := by
  obtain ⟨z,g1,hz,mz,pz⟩ := tests h pc (pc := 0x631) (by rw [tick61d,cond_false laws hv h hi];rfl)
  rw [← mz] at lk
  obtain ⟨y,g2,hy,my,py,lo,high,ok⟩ := readWest laws hv hm hM lk hz pz hb
  obtain ⟨x,v,e,west,hx,mx,px⟩ := hitWest hy py lo high ok
  rw [← my,← mx] at lk
  obtain ⟨r,g4,hr,mr,pr,ok'⟩ := readEast laws hv hm hM lk hx px
  obtain ⟨q,u,east,hq,mq,pq⟩ := hitEast hr pr ok'
  obtain ⟨t,g6,ht,mt,pt⟩ := bump hq pq
  rw [← mr,← mq,← mt] at lk
  have len := (column_len laws a hv (by omega) (j := 0) (by unfold Call.blocks;omega)).2.1
  refine ⟨t,v,u,_,((((g1.cat g2).cat west).cat g4).cat east).cat g6,ht,lk,pt,?_⟩
  exact .more (len (by unfold Call.blocks;omega)) (by simp) .last

private theorem loopRows (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {v0 v1 : Planes}
    (hv : a.valid = true) (hm : 65 ≤ a.m) (hM : a.m ≤ 128)
    (lk : Lookup a s.scratch) (h : Loop a s i v0 v1) (pc : s.pc = 0x61d)
    (ys : Bytes) (suf : a.y.drop i = ys) (len : i + ys.length = a.n) :
    ∃ t vs ts, Trail a (6*ys.length+2) s t ts ∧ Batch ys (duo a v0 v1) vs ts ∧ FinalRow a t vs := by
  induction ys generalizing i s v0 v1 with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst i
    obtain ⟨z,g,hz,_,pz⟩ := tests h pc (pc := 0x775) (by rw [tick61d,cond_true laws hv h];rfl)
    have shape : Shape a (duo a v0 v1) := by
      refine ⟨by simp [duo,blocks2 a hm hM],?_⟩
      intro j r hr
      match j with
      | 0 | 1 => simp [duo] at hr;subst r;rfl
      | _+2 => simp [duo] at hr
    obtain ⟨t,endGap,fin⟩ := double_finish laws hv hz.toFrame hz.dst pz shape hz.vr15 hz.vr8 hz.slot8 hz.vr9
    exact ⟨t,_,[],g.cat endGap,.nil _,fin⟩
  | cons b bs ih =>
    have hb : a.y[i]? = some b := by
      have e : (a.y.drop i)[0]? = some b := by rw [suf];rfl
      rw [List.getElem?_drop] at e;exact e
    simp only [List.length_cons] at len
    obtain ⟨z,v,u,ts,run,hz,lz,pz,line⟩ := stepByte laws hv hm hM lk h pc hb (by omega)
    have next : a.y.drop (i+1) = bs := by rw [← List.tail_drop,suf];rfl
    obtain ⟨t,vs,qs,way,batch,fin⟩ := ih lz hz pz next (by omega)
    exact ⟨t,vs,ts ++ qs,(run.cat way).mono (by rw [List.length_cons];omega),.cons line batch,fin⟩

theorem doubleRows (laws : MemoryRules) {a : Call} {s : Cpu} (hv : a.valid = true)
    (hm : 65 ≤ a.m) (hM : a.m ≤ 128) (h : Tables a s) (lk : Lookup a s.scratch) (pc : s.pc = 0x600) :
    Produced a s := by
  let z := tick a 0x600 s
  have ok : z.ok = (s.ok && inFrame a s 8 && inFrame a s 0x30) := by rfl
  have good : z.ok = true := by rw [ok];simp [h.ok,inFrame,h.sp,h.bp]
  have g : Gap a 1 s z := .quiet (by rw [pc];rfl) (valid_step h.toFrame pc rfl good)
  have hz : Loop a z 0 initial initial :=
    ⟨{h.toFrame with ok := good},h.dst,h.pitch,h.high,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨x,y,_⟩ := laws.extent hv
  have seedEq : seed a.x = duo a initial initial := by
    have ne : a.x ≠ [] := by intro e;rw [e,List.length_nil] at x;omega
    have ne' : a.x.drop 64 ≠ [] := by
      intro e;have l := List.length_drop (i := 64) (l := a.x);rw [e,List.length_nil] at l;omega
    unfold seed
    rw [show (a.x.length + 63)/64 = 2 by omega]
    simp [duo,Call.column,splitRow,ne,ne']
  obtain ⟨t,vs,ts,run,batch,fin⟩ := loopRows laws hv hm hM (s := z) lk hz rfl a.y (by simp) (by omega)
  rw [← seedEq] at batch
  refine ⟨t,vs,ts,(g.cat run).mono ?_,batch,fin⟩
  rw [rowBound,y,blocks2 a hm hM];omega

end NobleByteLev.Blocks.Native
