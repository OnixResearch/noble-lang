import NobleBlocksCuts

/-! For widths 4–64, the row fits in one pair of registers. Each iteration
loads two target bytes. The first update spills the lookup offsets for the
second, so the second lookup must use those offsets, not a fresh index. -/
set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)

set_option maxRecDepth 12000
set_option maxHeartbeats 280000

private def yb1v (a : Call) (s : Cpu) : W := (loadHeap a s (s.r .r15 + (s.slot 0x20 <<< 1)) true).getD 0
private def yb2v (a : Call) (s : Cpu) : W := (loadHeap a s (s.r .r15 + (s.slot 0x20 <<< 1) + 1) true).getD 0
private def yb0v (a : Call) (s : Cpu) : W := (loadHeap a s (s.slot 0x68) true).getD 0

private def ready (a : Call) (s : Cpu) (d : Nat) :=
  inFrame a s d && (s.stack (48+d)).isSome

private def lo (a : Call) (s : Cpu) (x : W) :=
  loadHeap a s (s.slot 0x50 + (x &&& 15) * s.slot 0x48) false
private def hi (a : Call) (s : Cpu) (x : W) :=
  loadHeap a s (s.slot 0x58 + (x >>> 4) * s.slot 0x48) false

private theorem odd_ok (a : Call) (s : Cpu) :
    (tick a 0x40c s).ok = (s.ok && ready a s 0x68 && (loadHeap a s (s.slot 0x68) true).isSome &&
      ready a s 0x48 && ready a s 0x48 && ready a s 0x50 && (lo a s (yb0v a s)).isSome &&
      ready a s 0x58 && (hi a s (yb0v a s)).isSome) := by rfl

private theorem first_pair_ok (a : Call) (s : Cpu) :
    (tick a 0x492 s).ok = (s.ok && ready a s 0x20 &&
      (loadHeap a s (s.r .r15 + (s.slot 0x20 <<< 1)) true).isSome &&
      (loadHeap a s (s.r .r15 + (s.slot 0x20 <<< 1) + 1) true).isSome &&
      ready a s 0x48 && ready a s 0x48 && ready a s 0x50 && (lo a s (yb1v a s)).isSome &&
      ready a s 0x58 && (hi a s (yb1v a s)).isSome) := by rfl

private theorem offsets_ok (a : Call) (s : Cpu) :
    (tick a 0x4de s).ok = (s.ok && inFrame a s 8 && ready a s 0x48 && inFrame a s 0x10 &&
      ready a s 0x48 && inFrame a s 0x18 && (inFrame a s 8 && true)) := by rfl

private theorem second_ok (a : Call) (s : Cpu) :
    (tick a 0x561 s).ok = (s.ok && ready a s 0x50 && ready a s 0x10 &&
      (loadHeap a s (s.slot 0x50 + s.slot 0x10) false).isSome &&
      ready a s 0x58 && ready a s 0x18 && (loadHeap a s (s.slot 0x58 + s.slot 0x18) false).isSome) := by rfl

private theorem w_add (x y : Nat) : w x + w y = w (x + y) := (BitVec.ofNat_add x y).symm
private theorem w_mul (x y : Nat) : w x * w y = w (x * y) := (BitVec.ofNat_mul x y).symm

private theorem w_shiftl (i : Nat) : w i <<< 1 = w (2 * i) := by
  have h : w i <<< 1 = w i * w 2 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl
  rw [h, w_mul]; congr 1; omega

private theorem w_shiftr (x : Nat) (h : x < 2^64) : w x >>> 1 = w (x / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show (2:Nat)^1 = 2 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have h2 : x / 2 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt h2]
private theorem add_one (i : Nat) : w i + 1 = w (i + 1) := by
  have h : w i + 1 = w i + w 1 := rfl
  rw [h, w_add]
private theorem low_nibble (b : UInt8) : byteW b &&& 15 = w (lowBucket b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,show (15:W).toNat = 2^4-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  simp [byteW, lowBucket, w, Nat.mod_eq_of_lt (show b.toNat < 2^64 by have := b.toBitVec.isLt; change b.toNat < 256 at this; omega)]
  omega

private theorem high_nibble (b : UInt8) : byteW b >>> 4 = w (highBucket b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 256 := b.toBitVec.isLt
  simp [BitVec.toNat_ushiftRight,byteW,highBucket,Nat.shiftRight_eq_div_pow,w]
  omega

private theorem in_range {buf : Buf} {i : Nat} {v : W}
    (h : loadBytes buf i 8 = some v) : i < buf.size := by
  by_cases lt : i < buf.size
  · exact lt
  rw [show (8 : Nat) = 7+1 by rfl,loadBytes,Array.getElem?_eq_none (by omega)] at h
  cases h

private def Matches (a : Call) (b : UInt8) (v : W) :=
  v &&& keep a.x.length = eqMask a.x b &&& keep a.x.length

private theorem lookup_mask (laws : MemoryRules) {a : Call} {s : Cpu} (hv : a.valid = true)
    (hs : Tables a s) (lk : Lookup a s.scratch) (small : a.m ≤ 64) (b : UInt8) :
    ∃ x y, lo a s (byteW b) = some x ∧ hi a s (byteW b) = some y ∧ Matches a b (x &&& y) := by
  obtain ⟨x,y,l,h,mask⟩ := lk b 0 (by unfold Call.blocks; omega)
  have col : a.column 0 = a.x := by
    simp [Call.column, List.take_of_length_le (show a.x.length ≤ 64 from (laws.extent hv).1 ▸ small)]
  simp only [col,Nat.mul_zero,Nat.add_zero] at l h mask
  have lt := in_range l
  have ht := in_range h
  rw [hs.size] at lt ht
  refine ⟨x,y,?_,?_,mask⟩
  · rw [lo,hs.base.val,hs.pitch.val,low_nibble,w_mul,laws.read hv _ lt]; exact l
  · rw [hi,hs.high.val,hs.pitch.val,high_nibble,w_mul,BitVec.add_assoc,w_add,laws.read hv _ ht]
    exact h

private theorem ready_of {a : Call} {s : Cpu} {v : W} {off : Nat}
    (hs : Tables a s) (val : Has s off v) (legal : 8 ≤ off ∧ off ≤ 224 ∧ off % 8 = 0) :
    ready a s off = true := by
  rw [ready,show s.stack (48+off) = _ from val]
  simp [inFrame,hs.sp,hs.bp,legal.1,legal.2.1,legal.2.2]

private theorem valid_step {a : Call} {s t : Cpu} {pc : Nat} (hs : Tables a s)
    (atPC : s.pc = pc) (eq : tick a pc s = t) (ok : t.ok = true) : advance a s = some t := by
  simp [advance,atPC,eq,hs.ok,hs.live,ok]

-- The machine processes one odd leading byte, then n/2 pairs. Pair A
-- computes and spills the offsets for B while updating the current planes.
private structure Inside (a : Call) (p i : Nat) (s : Cpu) : Prop extends Tables a s where
  startY : s.r .r15 = a.yptr + w p
  iter : Has s 0x20 (w i)
  limit : Has s 0x28 (w (a.n/2))
  lookup : Lookup a s.scratch

private structure Loop (a : Call) (p i : Nat) (s : Cpu) (v : Planes) : Prop extends Inside a p i s where
  pc : s.pc = 0x481
  low : s.r .r14 = v.lo
  upper : s.r .r9 = v.hi

private structure Mid (a : Call) (p i : Nat) (s : Cpu) (v : Planes) (c : UInt8) : Prop
    extends Inside a p i s where
  pc : s.pc = 0x561
  low : s.r .r13 = v.lo
  upper : s.r .r8 = v.hi
  nextLo : Has s 0x10 ((byteW c &&& 15) * s.slot 0x48)
  nextHi : Has s 0x18 ((byteW c >>> 4) * s.slot 0x48)

private def sample (a : Call) (b : UInt8) (v u : Planes) : Token :=
  ⟨⟨a.x,v⟩,b,bits zero,u,none⟩

private theorem hit_fits {a : Call} {v : Planes} {j : Inputs} {b : UInt8}
    (small : a.x.length ≤ 64) (src : j.prev = v) (mask : Matches a b j.mask)
    (edge : j.edge = 0) (carry : j.carry = 0) :
    fits j ⟨a.x,v⟩ b (bits zero) = true := by
  simp only [fits,same,src,edge,carry,beq_self_eq_true,small,decide_true,
    show j.mask &&& keep _ = _ from mask]
  rfl

private theorem pairA_result (t : Cpu) : t.r .r13 = (result t .pairA).lo ∧
    t.r .r8 = (result t .pairA).hi := ⟨rfl, rfl⟩

private theorem hit_a {a : Call} {p i : Nat} {z : Cpu} {v : Planes} {b c : UInt8}
    (hz : Inside a p i z) (pos : z.pc = 0x4de) (two : z.r .r12 = byteW c)
    (fitsA : fits (operands z .pairA) ⟨a.x,v⟩ b (bits zero) = true) :
    ∃ t u, Trail a 1 z t [sample a b v u] ∧ Mid a p i t u c := by
  let t := tick a 0x4de z
  have ok' : t.ok = true := by
    rw [show t.ok = _ from offsets_ok a z, hz.ok,ready_of hz.toTables hz.pitch (by decide)]
    simp only [inFrame,hz.sp,hz.bp,beq_self_eq_true]; rfl
  have ht : Inside a p i t := {hz with ok := ok'}
  have step := valid_step hz.toTables pos rfl ok'
  refine ⟨t,result t .pairA,.hit .pairA ⟨a.x,v⟩ b (bits zero) pos fitsA step,
    ht,rfl,(pairA_result t).1,(pairA_result t).2,?_,?_⟩
  · change some ((z.r .r12 &&& 15) * z.slot 0x48) = some ((byteW c &&& 15) * z.slot 0x48)
    rw [two]
  · change some ((z.r .r12 >>> 4) * z.slot 0x48) = some ((byteW c >>> 4) * z.slot 0x48)
    rw [two]

private theorem first_pair (laws : MemoryRules) {a : Call} {p i : Nat} {s : Cpu} {v : Planes}
    {b c : UInt8} (hv : a.valid = true) (small : a.m ≤ 64) (hs : Inside a p i s)
    (pc : s.pc = 0x492) (left : s.r .r14 = v.lo) (right : s.r .r9 = v.hi)
    (hb : a.y[p+2*i]? = some b) (hc : a.y[p+2*i+1]? = some c) :
    ∃ t u, Trail a 2 s t [sample a b v u] ∧ Mid a p i t u c := by
  have addr : s.r .r15 + (s.slot 0x20 <<< 1) = a.yptr + w (p+2*i) := by
    rw [hs.startY,hs.iter.val,w_shiftl,BitVec.add_assoc,w_add]
  have hb' := laws.readY hv s hb
  have hc' := laws.readY hv s hc
  rw [← addr] at hb'
  rw [← add_one, ← BitVec.add_assoc, ← addr] at hc'
  have one : yb1v a s = byteW b := by simp [yb1v,hb']
  have two : yb2v a s = byteW c := by rw [yb2v,hc']; rfl
  obtain ⟨x,y,l,h,mask⟩ := lookup_mask laws hv hs.toTables hs.lookup small b
  let z := tick a 0x492 s
  have ok : z.ok = true := by
    simp only [z,first_pair_ok,hs.ok,ready_of hs.toTables hs.iter (by decide),hb',hc',
      ready_of hs.toTables hs.pitch (by decide),ready_of hs.toTables hs.base (by decide),
      ready_of hs.toTables hs.high (by decide),one,l,h]; rfl
  have hz : Inside a p i z := {hs with ok := ok}
  have gap : Gap a 1 s z := .quiet (by rw [pc]; rfl) (valid_step hs.toTables pc rfl ok)
  have reg : z.r .r10 = (lo a s (yb1v a s)).getD 0 &&& (hi a s (yb1v a s)).getD 0 := by rfl
  have fitsA : fits (operands z .pairA) ⟨a.x,v⟩ b (bits zero) = true := by
    apply hit_fits (a := a) (by rw [(laws.extent hv).1]; exact small) _ _ rfl rfl
    · change (⟨s.r .r14,s.r .r9⟩ : Planes) = v
      rw [left,right]
    · change Matches a b (z.r .r10)
      rw [reg,one,l,h]; exact mask
  have second : z.r .r12 = byteW c := by
    change yb2v a s = _
    exact two
  obtain ⟨t,u,path,mid⟩ := hit_a (v := v) (b := b) hz rfl second fitsA
  exact ⟨t,u,gap.cat path,mid⟩

private theorem back_pair {a : Call} {p i : Nat} {t : Cpu} (ht : Inside a p i t)
    (pu : t.pc = 0x5cb) : ∃ u, Gap a 1 t u ∧ Loop a p (i+1) u (result t .pairB) := by
  let u := tick a 0x5cb t
  have ok' : u.ok = true := by
    change (t.ok && ready a t 0x20 && inFrame a t 0x20) = true
    rw [ht.ok, ready_of ht.toTables ht.iter (by decide)]
    simp only [inFrame,ht.sp,ht.bp,beq_self_eq_true]; rfl
  have endPath : Gap a 1 t u := .quiet (by rw [pu];rfl) (valid_step ht.toTables pu rfl ok')
  have it : Has u 0x20 (w (i+1)) := by
    change some (t.slot 0x20 + 1) = some (w (i+1))
    rw [ht.iter.val, add_one]
  have hu : Inside a p (i+1) u := {ht with ok := ok',iter := it}
  exact ⟨u,endPath,hu,rfl,rfl,rfl⟩

private theorem hit_b {a : Call} {p i : Nat} {z : Cpu} {v : Planes} {c : UInt8}
    (hz : Inside a p i z) (pos : z.pc = 0x57f)
    (fit : fits (operands z .pairB) ⟨a.x,v⟩ c (bits zero) = true) :
    ∃ u w', Trail a 2 z u [sample a c v w'] ∧ Loop a p (i+1) u w' := by
  let t := tick a 0x57f z
  have ht : Inside a p i t := {hz with}
  have step := valid_step hz.toTables pos (t := t) rfl ht.ok
  obtain ⟨u,g,hu⟩ := back_pair ht rfl
  exact ⟨u,result t .pairB,(Trail.hit .pairB ⟨a.x,v⟩ c (bits zero) pos fit step).cat g,hu⟩

private theorem second_pair (laws : MemoryRules) {a : Call} {p i : Nat} {s : Cpu} {v : Planes}
    {c : UInt8} (hv : a.valid = true) (small : a.m ≤ 64) (hs : Mid a p i s v c) :
    ∃ t u, Trail a 3 s t [sample a c v u] ∧ Loop a p (i+1) t u := by
  obtain ⟨x,y,l,h,mask⟩ := lookup_mask laws hv hs.toTables hs.lookup small c
  let z := tick a 0x561 s
  unfold lo at l
  unfold hi at h
  have ok : z.ok = true := by
    simp only [z,second_ok,hs.ok,ready_of hs.toTables hs.nextLo (by decide),
      ready_of hs.toTables hs.nextHi (by decide),ready_of hs.toTables hs.base (by decide),
      ready_of hs.toTables hs.high (by decide),hs.nextLo.val,hs.nextHi.val,l,h]; rfl
  have hz : Inside a p i z := {hs.toInside with ok := ok}
  have gap : Gap a 1 s z := .quiet (by rw [hs.pc]; rfl) (valid_step hs.toTables hs.pc rfl ok)
  have reg : z.r .r10 = (loadHeap a s (s.slot 0x50 + s.slot 0x10) false).getD 0 &&&
      (loadHeap a s (s.slot 0x58 + s.slot 0x18) false).getD 0 := by rfl
  have fit : fits (operands z .pairB) ⟨a.x,v⟩ c (bits zero) = true := by
    apply hit_fits (a := a) (by rw [(laws.extent hv).1]; exact small) _ _ rfl rfl
    · change (⟨s.r .r13,s.r .r8⟩ : Planes) = v
      rw [hs.low,hs.upper]
    · change Matches a c (z.r .r10)
      rw [reg,hs.nextLo.val,hs.nextHi.val,l,h]; exact mask
  obtain ⟨t,u,path,loop⟩ := hit_b (v := v) (c := c) hz rfl fit
  exact ⟨t,u,gap.cat path,loop⟩

private def guard (a : Call) (s : Cpu) (next : Nat) : Cpu :=
  {s with pc := next
          r := updateReg (updateReg s.r .rax (s.slot 0x20)) .rcx (s.slot 0x28)
          flags := some (flagsOfSub (s.slot 0x20) (s.slot 0x28))
          ok := s.ok && ready a s 0x20 && ready a s 0x28 && true}

private def stop (s : Cpu) := evalCond .uge (flagsOfSub (s.slot 0x20) (s.slot 0x28))
private def forward (s : Cpu) (pc : Nat) := if s.pc ≤ pc then compact s else s

private theorem guard_eq (a : Call) (s : Cpu) :
    tick a 0x481 s = forward (if stop s then guard a s 0x5db else guard a s 0x492) 0x481 := by rfl

private theorem branch (laws : MemoryRules) {a : Call} {p i : Nat} {s : Cpu} {v : Planes}
    (hv : a.valid = true) (hs : Loop a p i s v) (le : i ≤ a.n/2) :
    ∃ t, Gap a 1 s t ∧ Inside a p i t ∧ t.r .r14 = v.lo ∧ t.r .r9 = v.hi ∧
      t.pc = if i < a.n/2 then 0x492 else 0x5db := by
  have sz := (laws.extent hv).2.2.2
  have br : stop s = decide (a.n / 2 ≤ i) := by
    rw [Bool.eq_iff_iff]
    simp [stop,evalCond,flagsOfSub,hs.iter.val,hs.limit.val,w,
      Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show a.n/2 < 2^64 by omega)]
  let t := guard a s (if i < a.n/2 then 0x492 else 0x5db)
  have eq : tick a 0x481 s = t := by
    rw [guard_eq,br]
    by_cases h : i < a.n/2
    · simp only [t,h,show ¬a.n/2 ≤ i by omega,decide_false,Bool.false_eq_true,↓reduceIte]; rfl
    · simp only [t,h,show a.n/2 ≤ i by omega,decide_true,↓reduceIte]; rfl
  have ok : t.ok = true := by
    simp only [t,guard,hs.ok,ready_of hs.toTables hs.iter (by decide),ready_of hs.toTables hs.limit (by decide)]; rfl
  exact ⟨t,.quiet (by rw [hs.pc];rfl) (valid_step hs.toTables hs.pc eq ok),
    {hs.toInside with ok := ok}, hs.low,hs.upper,rfl⟩

private structure Lead (a : Call) (p : Nat) (s : Cpu) : Prop extends Tables a s where
  parity : s.r .rdi = w p
  limit : Has s 0x28 (w (a.n/2))
  lookup : Lookup a s.scratch

private theorem enter_pairs {a : Call} {s : Cpu} {p : Nat} {v : Planes}
    (hs : Lead a p s) (pc : s.pc = 0x474) (left : s.r .r14 = v.lo) (right : s.r .r9 = v.hi) :
    ∃ t, Gap a 1 s t ∧ Loop a p 0 t v := by
  let t := tick a 0x474 s
  have ok : t.ok = true := by
    change (s.ok && ready a s 0x68 && inFrame a s 0x20) = true
    rw [hs.ok,ready_of hs.toTables hs.yptr (by decide)]
    simp only [inFrame,hs.sp,hs.bp,beq_self_eq_true]; rfl
  have ht : Tables a t := {hs.toTables with ok := ok}
  refine ⟨t,.quiet (by rw [pc];rfl) (valid_step hs.toTables pc rfl ok),
    ⟨ht,?_,rfl,hs.limit,hs.lookup⟩,rfl,left,right⟩
  change s.slot 0x68 + s.r .rdi = _
  rw [hs.yptr.val,hs.parity]

private theorem odd_visit {a : Call} {z : Cpu} {b : UInt8} (hz : Lead a 1 z) (pos : z.pc = 0x44e)
    (fit : fits (operands z .odd) ⟨a.x,initial⟩ b (bits zero) = true) :
    ∃ u v, Trail a 2 z u [sample a b initial v] ∧ Loop a 1 0 u v := by
  let t := tick a 0x44e z
  have ht : Lead a 1 t := {hz with}
  have step := valid_step hz.toTables pos (t := t) rfl ht.ok
  have rlo (x : Cpu) : x.r .r14 = (result x .odd).lo := rfl
  have rhi (x : Cpu) : x.r .r9 = (result x .odd).hi := rfl
  obtain ⟨u,g,loop⟩ := enter_pairs (v := result t .odd) ht rfl (rlo t) (rhi t)
  exact ⟨u,result t .odd,(Trail.hit .odd ⟨a.x,initial⟩ b (bits zero) pos fit step).cat g,loop⟩

private theorem odd (laws : MemoryRules) {a : Call} {s : Cpu} {b : UInt8}
    (hv : a.valid = true) (small : a.m ≤ 64) (hs : Lead a 1 s) (pc : s.pc = 0x40c)
    (hb : a.y[0]? = some b) :
    ∃ t v, Trail a 3 s t [sample a b initial v] ∧ Loop a 1 0 t v := by
  have readB := laws.readY hv s hb
  rw [show a.yptr + w 0 = a.yptr from BitVec.add_zero _,← hs.yptr.val] at readB
  have b0 : yb0v a s = byteW b := by simp [yb0v,readB]
  obtain ⟨x,y,l,h,mask⟩ := lookup_mask laws hv hs.toTables hs.lookup small b
  let z := tick a 0x40c s
  have ok : z.ok = true := by
    simp only [z,odd_ok,hs.ok,ready_of hs.toTables hs.yptr (by decide),readB,
      ready_of hs.toTables hs.pitch (by decide),ready_of hs.toTables hs.base (by decide),
      ready_of hs.toTables hs.high (by decide),b0,l,h]; rfl
  have hz : Lead a 1 z := {hs with ok := ok}
  have gap : Gap a 1 s z := .quiet (by rw [pc];rfl) (valid_step hs.toTables pc rfl ok)
  have reg : z.r .r10 = (lo a s (yb0v a s)).getD 0 &&& (hi a s (yb0v a s)).getD 0 := by rfl
  have fit : fits (operands z .odd) ⟨a.x,initial⟩ b (bits zero) = true := by
    apply hit_fits (a := a) (by rw [(laws.extent hv).1]; exact small) rfl _ rfl rfl
    change Matches a b (z.r .r10)
    rw [reg,b0,l,h]; exact mask
  obtain ⟨t,v,path,loop⟩ := odd_visit (b := b) hz rfl fit
  exact ⟨t,v,gap.cat path,loop⟩

private def brOk (s : Cpu) : Cpu := {s with ok := s.ok && true}
private abbrev slotA (d : Nat) : Address := ⟨.rbp, none, -(w d)⟩
private def jcc3 (u : Cpu) (pc : Nat) : Cpu := {brOk u with pc := pc}
private def c3de10 (a : Call) (s : Cpu) : Cpu :=
  let u1 := step a {s with pc := 0x40c} (.reg (.xorSelf32 .r14))
  let u2 := step a u1 (.reg (.movImm32S .r9 0xffffffff))
  let u3 := step a u2 (.reg (.xorSelf32 .r13))
  let u4 := step a u3 (.reg (.xorSelf32 .r8))
  let u5 := step a u4 (.load false .rdi (slotA 0xb8))
  let u6 := step a u5 (.reg (.aluRI8 .band .rdi 0x01))
  let u7 := step a u6 (.load false .rax (slotA 0xb8))
  let u8 := step a u7 (.reg (.shiftImm8 .shr .rax 1))
  let u9 := step a u8 (.store false (slotA 0x28) .rax)
  step a u9 (.reg (.testSelf .rdi))

private def cond3de (_a : Call) (s : Cpu) : Bool :=
  evalCond .eq (flagsOfTest (s.slot 0xb8 &&& (0x01#8).signExtend 64))
private theorem t3de (a : Call) (s : Cpu) :
    tick a 0x3de s = forward (if cond3de a s then jcc3 (c3de10 a s) 0x474
      else jcc3 (c3de10 a s) 0x40c) 0x3de := by rfl

private theorem leading (laws : MemoryRules) {a : Call} {s : Cpu}
    (hv : a.valid = true) (hs : Tables a s) (lk : Lookup a s.scratch) (pc : s.pc = 0x3de) :
    ∃ t, Gap a 1 s t ∧ Lead a (a.n%2) t ∧ t.r .r14 = initial.lo ∧ t.r .r9 = initial.hi ∧
      t.pc = if a.n%2 = 0 then 0x474 else 0x40c := by
  have n : a.n < 2^64 := by have := (laws.extent hv).2.2.2; omega
  have half := w_shiftr _ n
  have par : s.slot 0xb8 &&& (0x01#8).signExtend 64 = w (a.n % 2) := by
    rw [hs.n.val,show (0x01#8).signExtend 64 = w (2^1-1) by rfl,← BitVec.ofNat_and,
      Nat.and_two_pow_sub_one_eq_mod]
  have eqz : cond3de a s = decide (a.n%2 = 0) := by
    unfold cond3de; rw [par]
    rcases (show a.n%2 = 0 ∨ a.n%2 = 1 by omega) with e | e <;> rw [e] <;> rfl
  let t := jcc3 (c3de10 a s) (if a.n%2 = 0 then 0x474 else 0x40c)
  have eq : tick a 0x3de s = t := by
    rw [t3de,eqz]
    by_cases h : a.n%2 = 0
    · simp only [t,h,decide_true,↓reduceIte]; rfl
    · simp only [t,h,decide_false,Bool.false_eq_true,↓reduceIte]; rfl
  have ok : t.ok = true := by
    change (s.ok && ready a s 0xb8 && ready a s 0xb8 && inFrame a s 0x28 && true) = true
    rw [hs.ok,ready_of hs hs.n (by decide)]
    simp only [inFrame,hs.sp,hs.bp,beq_self_eq_true]; rfl
  have ht : Tables a t := {hs with ok := ok}
  have lim : Has t 0x28 (w (a.n / 2)) := by
    change some (s.slot 0xb8 >>> 1) = _
    rw [hs.n.val,half]
  exact ⟨t,.quiet (by rw [pc];rfl) (valid_step hs pc eq ok),⟨ht,par,lim,lk⟩,rfl,rfl,rfl⟩

private theorem one_shape {a : Call} {v : Planes} (size : a.x.length = a.m) (sm : a.m ≤ 64) :
    Shape a [⟨a.x,v⟩] := by
  constructor
  · simp [Call.blocks]; omega
  · intro j r idx
    cases j with
    | succ j => simp at idx
    | zero =>
      simp at idx
      subst r
      simp [Call.column, List.take_of_length_le (show a.x.length ≤ 64 by omega)]

private theorem pair_loop (laws : MemoryRules) {a : Call} (hv : a.valid = true)
    (hm : 4 ≤ a.m) (sm : a.m ≤ 64) {p : Nat} (hp : p = a.n % 2) (rem : Nat)
    {s : Cpu} {i : Nat} {v : Planes} (count : i+rem = a.n/2) (hs : Loop a p i s v) :
    ∃ t r ts, Trail a (6*rem+2) s t ts ∧ Batch (a.y.drop (p+2*i)) [⟨a.x,v⟩] [r] ts ∧
      FinalRow a t [r] := by
  obtain ⟨sx,sy,_,_⟩ := laws.extent hv
  induction rem generalizing s i v with
  | zero =>
    obtain ⟨z,path,hz,left,right,pc⟩ := branch laws hv hs (by omega)
    rw [ite_eq_right (by omega)] at pc
    obtain ⟨t,g,ht⟩ := finish_one laws (r := ⟨a.x,v⟩) hv (by omega) hz.toFrame hz.dst
      (one_shape sx sm) (.inr ⟨pc,left,right⟩)
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨t,_,[],path.cat g,.nil _,ht⟩
  | succ rem ih =>
    obtain ⟨z,path,hz,left,right,pc⟩ := branch laws hv hs (by omega)
    rw [ite_eq_left (by omega)] at pc
    have h₁ : p+2*i < a.y.length := by omega
    have h₂ : p+2*i+1 < a.y.length := by omega
    have hb := List.getElem?_eq_getElem h₁
    have hc := List.getElem?_eq_getElem h₂
    obtain ⟨q,u,fst,mid⟩ := first_pair laws hv sm hz pc left right hb hc
    obtain ⟨m,w',snd,loop⟩ := second_pair laws hv sm mid
    obtain ⟨t,r,ts,rest,batch,ht⟩ := ih (by omega) loop
    rw [List.drop_eq_getElem_cons h₁, List.drop_eq_getElem_cons h₂,
      show p+2*i+1+1 = p+2*(i+1) by omega]
    refine ⟨t,r,_,(((path.cat fst).cat snd).cat rest).mono (by omega),?_,ht⟩
    exact Batch.cons (xs := [sample a _ v u]) (ys := sample a _ u w' :: ts) (Line.last (r := ⟨a.x,v⟩) (v := u) (out := none))
      (Batch.cons (xs := [sample a _ u w']) (ys := ts) (Line.last (r := ⟨a.x,u⟩) (v := w') (out := none)) batch)

private theorem seed_one {x : Bytes} (hpos : 0 < x.length) (hle : x.length ≤ 64) :
    seed x = [⟨x, initial⟩] := by
  unfold seed
  rw [show (x.length + 63)/64 = 1 by omega]
  have hne : x ≠ [] := by intro h; subst h; simp at hpos
  simp [splitRow, hne, List.take_of_length_le hle]

theorem shortRows (laws : MemoryRules) {a : Call} {s : Cpu} (hv : a.valid = true)
    (hm : 4 ≤ a.m) (sm : a.m ≤ 64) (hs : Tables a s) (lk : Lookup a s.scratch)
    (pc : s.pc = 0x3de) : Produced a s := by
  obtain ⟨sx,sy,mn,_⟩ := laws.extent hv
  have blocks : a.blocks = 1 := by unfold Call.blocks; omega
  obtain ⟨u,g,hu,left,right,pos⟩ := leading laws hv hs lk pc
  unfold Produced
  rw [seed_one (by omega) (by omega)]
  by_cases even : a.n%2 = 0
  · rw [ite_eq_left even] at pos
    obtain ⟨z,g',hz⟩ := enter_pairs (v := initial) hu pos left right
    obtain ⟨t,r,ts,path,batch,fin⟩ := pair_loop laws hv hm sm rfl (a.n/2) (by omega) hz
    rw [even,show (0:Nat)+2*0 = 0 by rfl,List.drop_zero] at batch
    exact ⟨t,[r],ts,((g.cat g').cat path).mono (by unfold rowBound;rw [blocks];omega),batch,fin⟩
  · rw [ite_eq_right even] at pos
    have par : a.n%2 = 1 := by omega
    rw [par] at hu
    have npos : 0 < a.y.length := by omega
    obtain ⟨z,v,visit,hz⟩ := odd laws hv sm hu pos (List.getElem?_eq_getElem npos)
    obtain ⟨t,r,ts,path,batch,fin⟩ := pair_loop laws hv hm sm par.symm (a.n/2) (by omega) hz
    refine ⟨t,[r],_,((g.cat visit).cat path).mono (by unfold rowBound;rw [blocks];omega),?_,fin⟩
    have full := Batch.cons (Line.last (r := ⟨a.x,initial⟩) (v := v) (b := a.y[0]) (out := none)) batch
    rw [show 1+2*0 = 0+1 by rfl,← List.drop_eq_getElem_cons npos,List.drop_zero] at full
    exact full

end NobleByteLev.Blocks.Native
