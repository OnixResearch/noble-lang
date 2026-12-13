import NobleBlocksCuts

set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/-! The wide row is computed into the *other* buffer, in address
order. First a full word, then pairs of full words, then an optional
single word and the (possibly short) last word. Each load is justified
at its actual read time, in particular across the combined store/load at
0xa3f. Combine the effects into one bounded Trail and one Line. -/
namespace Wide

-- The two rows are disjoint. The older one and the profile survive
-- each new write, including the read of the next word at 0xa3f.
private structure Base (a : Call) (i p q : Nat) (s : Cpu) : Prop extends RowFrame a s where
  iter : Has s 0xa0 (w i)
  pairs : Has s 0xc8 (w ((a.blocks-2)/2))
  single : Has s 0xc0 (w ((a.blocks-2)%2))
  lastM : Has s 0x70 (w (8*(a.blocks-1)))
  lastP : Has s 0x60 (w (16*(a.blocks-1)))
  penM : Has s 0x90 (w (8*(a.blocks-2)))
  penP : Has s 0x88 (w (16*(a.blocks-2)))
  penH : Has s 0x80 (w (16*(a.blocks-2)+8))
  src : s.r .r10 = a.base + w p
  dstPtr : s.r .r11 = a.base + w q

private def lowAddr (a : Call) (b : UInt8) := a.base + w (lowBucket b*a.pitch)
private def highAddr (a : Call) (b : UInt8) := a.base + w (16*a.pitch + highBucket b*a.pitch)

private structure Buckets (a : Call) (b : UInt8) (i p q : Nat) (s : Cpu) : Prop extends Base a i p q s where
  low : Has s 0x20 (lowAddr a b)
  upper : Has s 0x28 (highAddr a b)

private structure Edge (s : Cpu) (e : W × W) : Prop where
  edge : Has s 0x10 e.1
  carry : Has s 0x18 e.2

private structure Alt (s : Cpu) (e : W × W) : Prop where
  edge : Has s 0x38 e.1
  carry : Has s 0x30 e.2

private structure Index (s : Cpu) (j : Nat) : Prop where
  pair : Has s 0x40 (w j)
  off : s.r .r9 = w (16*(2*j+1))
  plus : s.r .rdi = w (16*(2*j+1)+8)

private def putChunk (buf : Buf) (q j : Nat) (v : Planes) :=
  writeBytes (q+16*j+8) v.hi 8 (writeBytes (q+16*j) v.lo 8 buf)

private def tok (r : Chunk) (b : UInt8) (e : W × W) (v : Planes) (out : Option (W × W)) : Token :=
  ⟨r,b,e,v,out⟩

private def matchWord (r : Chunk) (b : UInt8) (x : W) :=
  (x &&& keep r.x.length) = (eqMask r.x b &&& keep r.x.length)

private theorem ready {a : Call} {s : Cpu} {off : Nat} {v : W} (h : Frame a s) (hx : Has s off v)
    (hd : 8 ≤ off ∧ off ≤ 224 ∧ off % 8 = 0) :
    (inFrame a s off && (s.stack (48+off)).isSome) = true := by
  rw [show s.stack (48+off) = _ from hx]
  simp [inFrame,h.sp,h.bp,hd.1,hd.2.1,hd.2.2]

private theorem advance_ok {a : Call} {s t : Cpu} {pc : Nat} (h : Frame a s) (pos : s.pc = pc)
    (eq : tick a pc s = t) (ok : t.ok = true) : advance a s = some t := by
  simp [advance,pos,eq,h.ok,h.live,ok]

-- A row word and its mask in the memory preceding its use. Relate
-- loads by scratch contents so unrelated register changes are harmless.
private structure Feed (a : Call) (b : UInt8) (p j : Nat) (buf : Buf) (r : Chunk) : Prop where
  len : r.x.length ≤ 64
  old : ∀ t : Cpu, t.scratch = buf →
    loadHeap a t (a.base + w p + w (16*j)) false = some r.v.lo ∧
    loadHeap a t (a.base + w p + w (16*j+8)) false = some r.v.hi
  masks : ∀ t : Cpu, t.scratch = buf → ∃ l h,
    loadHeap a t (lowAddr a b + w (8*j)) false = some l ∧
    loadHeap a t (highAddr a b + w (8*j)) false = some h ∧ matchWord r b (l &&& h)

private theorem fit {r : Chunk} {b : UInt8} {e : W × W} {v : Inputs} (len : r.x.length ≤ 64)
    (prev : v.prev = r.v) (mask : matchWord r b v.mask) (edge : v.edge = e.1) (carry : v.carry = e.2) :
    fits v r b e = true := by
  simp only [fits,same,prev,edge,carry,beq_self_eq_true,len,decide_true,
    show v.mask &&& keep _ = _ from mask]; rfl

-- The number of initialized words and their columns grow together.
private structure Progress (a : Call) (rs : List Chunk) (p q : Nat) (buf : Buf)
    (j : Nat) (vs : List Chunk) : Prop where
  size : buf.size = a.space
  pairs : PairOffsets a p q
  lookup : Lookup a buf
  shape : Shape a rs
  old : Stored a buf p rs
  len : vs.length = j
  cols : ∀ k r, vs[k]? = some r → r.x = a.column k
  out : Stored a buf q vs

private theorem earlier (laws : MemoryRules) {a : Call} {buf : Buf} {q : Nat} {vs : List Chunk}
    (done : Stored a buf q vs) {i : Nat} {v : W} (behind : q + 16*vs.length ≤ i) :
    Stored a (writeBytes i v 8 buf) q vs := by
  intro j r hj
  have lt := List.getElem?_eq_some_iff.mp hj
  obtain ⟨lt,_⟩ := lt
  unfold Span
  rw [laws.preserve _ _ _ _ _ _ (Or.inr (by omega)),laws.preserve _ _ _ _ _ _ (Or.inr (by omega))]
  exact done _ _ hj

private theorem Progress.bound {a : Call} {p q j : Nat} {buf : Buf} {rs vs : List Chunk}
    (h : Progress a rs p q buf j vs) (hm : 129 ≤ a.m) (lt : j < a.blocks) :
    q+16*j+16 ≤ a.space := by
  obtain ⟨_,_,_,_,_,_⟩ := geom a hm
  rcases h.pairs with h | h <;> omega

private theorem Progress.push (laws : MemoryRules) {a : Call} {p q j : Nat} {buf : Buf}
    {rs vs : List Chunk} (h : Progress a rs p q buf j vs) (hm : 129 ≤ a.m)
    (lt : j < a.blocks) {r : Chunk} (idx : rs[j]? = some r) (v : Planes) :
    Progress a rs p q (putChunk buf q j v) (j+1) (vs ++ [⟨r.x,v⟩]) := by
  obtain ⟨_,_,_,_,_,_⟩ := geom a hm
  have dis : q+16*j+16 ≤ p ∨ p+16*a.blocks ≤ q+16*j := by
    rcases h.pairs with d | d <;> omega
  have front : 32*a.pitch ≤ q := by rcases h.pairs with d | d <;> omega
  have kept := earlier laws (i := q+16*j) (v := v.lo) h.out (by rw [h.len];omega)
  refine ⟨by rw [putChunk,laws.size,laws.size,h.size],h.pairs,?_,h.shape,?_,by simp [h.len],?_,?_⟩
  · exact lookup_write laws a _ (lookup_write laws a _ h.lookup (by omega) (by omega)) (by omega) (by omega)
  · have n := Nat.le_of_eq h.shape.1
    exact stored_write laws a _ (stored_write laws a _ h.old n (by omega)) n (by omega)
  · intro k z hz
    by_cases ins : k < vs.length
    · rw [List.getElem?_append_left ins] at hz; exact h.cols _ _ hz
    · rw [List.getElem?_append_right (by omega)] at hz
      have len := h.len
      have ke : k = j := by obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp hz; simp at l; omega
      rw [ke,len,Nat.sub_self] at hz
      simp at hz; subst z; rw [ke];exact h.shape.2 j r idx
  · intro k z hz
    by_cases ins : k < vs.length
    · rw [List.getElem?_append_left ins] at hz
      exact earlier laws (i := q+16*j+8) (v := v.hi) kept (by rw [h.len];omega) _ _ hz
    · rw [List.getElem?_append_right (by omega)] at hz
      have len := h.len
      have ke : k = j := by obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp hz; simp at l; omega
      rw [ke,len,Nat.sub_self] at hz
      simp at hz; subst z; rw [ke];exact span_write laws a buf (v := v) (h.bound hm lt) h.size

private theorem addr_add (n m : Nat) : w n + w m = w (n+m) := (BitVec.ofNat_add n m).symm

private theorem Progress.feed (laws : MemoryRules) {a : Call} {p q j : Nat} {buf : Buf}
    {rs vs : List Chunk} (h : Progress a rs p q buf j vs) (hv : a.valid = true) (hm : 129 ≤ a.m)
    (b : UInt8) (lt : j < a.blocks) :
    ∃ r, rs[j]? = some r ∧ Feed a b p j buf r ∧ (j+1 < a.blocks → r.x.length = 64) := by
  have jl : j < rs.length := by rw [h.shape.1]; exact lt
  let r := rs[j]
  have idx : rs[j]? = some r := List.getElem?_eq_getElem jl
  have col := h.shape.2 j r idx
  have len := column_len laws a hv (by omega) lt
  refine ⟨r,idx,⟨by rw [col];exact len.1,?_,?_⟩,by rw [col];exact len.2.1⟩
  · intro t st
    obtain ⟨bound,lo,hi⟩ := h.old j r idx
    rw [BitVec.add_assoc,addr_add,BitVec.add_assoc,addr_add,← Nat.add_assoc,
      laws.read hv t (by omega), laws.read hv t (by omega), st]
    exact ⟨lo,hi⟩
  · intro t st
    obtain ⟨lo,hi,l,h',mask⟩ := h.lookup b j lt
    have b1 := Nat.mul_le_mul_right a.pitch (show lowBucket b ≤ 15 by unfold lowBucket;omega)
    have b2 := Nat.mul_le_mul_right a.pitch (show highBucket b ≤ 15 by
      have hb : b.toNat < 256 := b.toBitVec.isLt; unfold highBucket;omega)
    obtain ⟨_,_,_,_,_,off⟩ := geom a hm
    have lim := off j lt
    refine ⟨lo,hi,?_,?_,?_⟩
    · rw [lowAddr, BitVec.add_assoc,addr_add,laws.read hv t (by omega),st];exact l
    · rw [highAddr, BitVec.add_assoc,addr_add,laws.read hv t (by omega),st];exact h'
    · unfold matchWord;rw [col];exact mask

private theorem Progress.close {a : Call} {p q i : Nat} {s : Cpu} {rs vs : List Chunk}
    (h : Progress a rs p q s.scratch a.blocks vs) (hs : Base a i q p s) (pc : s.pc = 0x870) :
    Outer a s i vs := by
  have swapped : PairOffsets a q p := by rcases h.pairs with d | d;exact .inr d.symm;exact .inl d.symm
  exact ⟨hs.toRowFrame,pc,h.lookup,hs.iter,hs.pairs,hs.single,hs.lastM,hs.lastP,hs.penM,hs.penP,
    hs.penH,⟨h.len,h.cols⟩,q,p,swapped,hs.src,hs.dstPtr,h.out⟩

private def flag (a : Call) (s : Cpu) (slot : Nat) : Bool :=
  inFrame a s slot && (s.stack (48+slot)).isSome

private def cmpSlots (a : Call) (s : Cpu) (l h pc : Nat) : Cpu :=
  {s with pc := pc
          r := updateReg (updateReg s.r .rax (s.slot l)) .rcx (s.slot h)
          flags := some (flagsOfSub (s.slot l) (s.slot h))
          ok := s.ok && flag a s l && flag a s h && true}

private def atEnd (s : Cpu) (l h : Nat) := evalCond .uge (flagsOfSub (s.slot l) (s.slot h))
private def jump (s : Cpu) (pc : Nat) := if s.pc ≤ pc then compact s else s

private theorem tick870 (a : Call) (s : Cpu) : tick a 0x870 s =
    jump (if atEnd s 0xa0 0xb8 then cmpSlots a s 0xa0 0xb8 0xca6 else cmpSlots a s 0xa0 0xb8 0x887) 0x870 := by rfl

private theorem tick961 (a : Call) (s : Cpu) : tick a 0x961 s =
    jump (if atEnd s 0x40 0xc8 then cmpSlots a s 0x40 0xc8 0xb05 else cmpSlots a s 0x40 0xc8 0x975) 0x961 := by rfl

private def testSingle (a : Call) (s : Cpu) (pc : Nat) :=
  {s with pc := pc
          r := updateReg s.r .rax (s.slot 0xc0)
          flags := some (flagsOfTest (s.slot 0xc0))
          ok := s.ok && flag a s 0xc0 && true}

private def skipSingle (s : Cpu) := evalCond .eq (flagsOfTest (s.slot 0xc0))

private theorem tickB05 (a : Call) (s : Cpu) : tick a 0xb05 s =
    jump (if skipSingle s then testSingle a s 0xbe1 else testSingle a s 0xb15) 0xb05 := by rfl

private theorem cmpIdx {s : Cpu} {l h m n : Nat} (i : Has s l (w m)) (limit : Has s h (w n))
    (sm : m < 2^64) (sn : n < 2^64) : atEnd s l h = decide (n ≤ m) := by
  rw [Bool.eq_iff_iff]
  simp [atEnd,evalCond,flagsOfSub,i.val,limit.val,w,Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt sn]

private theorem pairTest (laws : MemoryRules) {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} {j : Nat} {e : W × W}
    (hv : a.valid = true) (hs : Buckets a b i p q s) (pos : s.pc = 0x961) (ed : Edge s e)
    (iter : Has s 0x40 (w j)) (le : j ≤ (a.blocks-2)/2) :
    ∃ t, Gap a 1 s t ∧ Buckets a b i p q t ∧ t.scratch = s.scratch ∧ Edge t e ∧ Has t 0x40 (w j) ∧
      t.pc = if j = (a.blocks-2)/2 then 0xb05 else 0x975 := by
  have sz : (a.blocks-2)/2 < 2^64 := by
    obtain ⟨_,_,_,_⟩ := laws.extent hv;unfold Call.blocks;omega
  let t := cmpSlots a s 0x40 0xc8 (if j = (a.blocks-2)/2 then 0xb05 else 0x975)
  have eq : tick a 0x961 s = t := by
    rw [tick961,cmpIdx iter hs.pairs (by omega) sz]
    by_cases stop : j = (a.blocks-2)/2
    · rw [ite_eq_left (by simp;omega)]; unfold t; rw [ite_eq_left stop];rfl
    · rw [ite_eq_right (by simp;omega)]; unfold t; rw [ite_eq_right stop];rfl
  have ok : t.ok = true := by
    simp only [t,cmpSlots,flag,hs.ok,ready hs.toFrame iter (by decide),ready hs.toFrame hs.pairs (by decide)];rfl
  exact ⟨t,.quiet (by rw [pos];rfl) (advance_ok hs.toFrame pos eq ok),
    {hs with ok := ok},rfl,⟨ed.edge,ed.carry⟩,iter,rfl⟩

private theorem singleTest {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} {e : W × W}
    (hs : Buckets a b i p q s) (pos : s.pc = 0xb05) (ed : Edge s e) :
    ∃ t, Gap a 1 s t ∧ Buckets a b i p q t ∧ t.scratch = s.scratch ∧ Edge t e ∧
      t.pc = if (a.blocks-2)%2 = 0 then 0xbe1 else 0xb15 := by
  let t := testSingle a s (if (a.blocks-2)%2 = 0 then 0xbe1 else 0xb15)
  have eq : tick a 0xb05 s = t := by
    rw [tickB05,skipSingle,hs.single.val]
    rcases (show (a.blocks-2)%2 = 0 ∨ (a.blocks-2)%2 = 1 by omega) with c | c <;>
      unfold t <;> rw [c] <;> rfl
  have ok : t.ok = true := by
    simp only [t,testSingle,flag,hs.ok,ready hs.toFrame hs.single (by decide)];rfl
  exact ⟨t,.quiet (by rw [pos];rfl) (advance_ok hs.toFrame pos eq ok),
    {hs with ok := ok},rfl,⟨ed.edge,ed.carry⟩,rfl⟩

private theorem beginRow (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {b : UInt8}
    {rs : List Chunk} (hv : a.valid = true) (hs : Outer a s i rs) (hy : a.y[i]? = some b) :
    ∃ t p q, Gap a 1 s t ∧ Base a i p q t ∧ t.pc = 0x887 ∧ Progress a rs p q t.scratch 0 [] := by
  obtain ⟨_,n,_,limit⟩ := laws.extent hv
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hy
  let t := cmpSlots a s 0xa0 0xb8 0x887
  have eq : tick a 0x870 s = t := by
    rw [tick870,cmpIdx hs.iter hs.n (by omega) (by omega),ite_eq_right (by simp;omega)]
    rfl
  have ok : t.ok = true := by
    simp only [t,cmpSlots,flag,hs.ok,ready hs.toFrame hs.iter (by decide),ready hs.toFrame hs.n (by decide)]
    rfl
  obtain ⟨p,q,pair,src,dst,old⟩ := hs.rows
  refine ⟨t,p,q,.quiet (by rw [hs.pc];rfl) (advance_ok hs.toFrame hs.pc eq ok),
    ⟨{hs.toRowFrame with ok := ok},hs.iter,hs.pairs,hs.single,hs.lastM,hs.lastP,hs.penM,hs.penP,
      hs.penH,src,dst⟩,rfl,hs.size,pair,hs.lookup,hs.shape,old,rfl,?_,?_⟩ <;> simp [Stored]

-- The unconsumed suffix has one member per remaining block, with
-- all non-final blocks full. Build Line in reverse proof order, while
-- the scratch invariant grows in forward execution order.
private theorem uncons {rs : List Chunk} {j : Nat} {r : Chunk} (idx : rs[j]? = some r) :
    rs.drop j = r :: rs.drop (j+1) := by
  have h : (rs.drop j)[0]? = some r := by rw [List.getElem?_drop];exact idx
  rw [← List.tail_drop]
  cases e : rs.drop j with
  | nil => simp [e] at h
  | cons x xs => simp [e] at h;subst x;rfl

private def Suffix (a : Call) (i : Nat) (b : UInt8) (e : W × W) (rs vs : List Chunk)
    (j k : Nat) (s : Cpu) : Prop :=
  ∃ t us ts, Trail a k s t ts ∧ Line b e (rs.drop j) us ts ∧ Outer a t (i+1) (vs ++ us)

private theorem Suffix.quiet {a : Call} {i : Nat} {b : UInt8} {e : W × W} {rs vs : List Chunk}
    {j k m n : Nat} {s t : Cpu} (h : Suffix a i b e rs vs j k t) (gap : Gap a m s t)
    (le : m + k ≤ n) : Suffix a i b e rs vs j n s := by
  obtain ⟨z,us,ts,run,line,hz⟩ := h
  exact ⟨z,us,ts,(gap.cat run).mono le,line,hz⟩

private theorem Suffix.push {a : Call} {i : Nat} {b : UInt8} {e e' : W × W} {rs vs : List Chunk}
    {j k m n : Nat} {s t : Cpu} {r : Chunk} {v : Planes}
    (h : Suffix a i b e' rs (vs ++ [⟨r.x,v⟩]) (j+1) k t)
    (way : Trail a m s t [tok r b e v (some e')]) (idx : rs[j]? = some r)
    (full : r.x.length = 64) (next : j+1 < rs.length) (le : m + k ≤ n) :
    Suffix a i b e rs vs j n s := by
  obtain ⟨z,us,ts,run,line,hz⟩ := h
  have ne : rs.drop (j+1) ≠ [] := by
    intro eq;have len := List.length_drop (i := j+1) (l := rs);rw [eq,List.length_nil] at len;omega
  rw [List.append_assoc] at hz
  refine ⟨z,⟨r.x,v⟩::us,_,(way.cat run).mono le,?_,hz⟩
  rw [uncons idx];exact .more full ne line

namespace WHead

/-- The byte loaded from `y[i]` by the head fragment, as a word. -/
private def hb (a : Call) (s : Cpu) : W := (loadHeap a s (s.slot 0x68 + s.slot 0xa0) true).getD 0
/-- The low bucket address the head fragment spills at 0x20. -/
private def hl (a : Call) (s : Cpu) : W := s.slot 0x50 + (hb a s &&& 15) * s.slot 0x48
/-- The high bucket address the head fragment spills at 0x28. -/
private def hu (a : Call) (s : Cpu) : W := s.slot 0x58 + (hb a s >>> 4) * s.slot 0x48

private theorem head_ok (a : Call) (s : Cpu) :
    (tick a 0x887 s).ok = (s.ok &&
      (inFrame a s 0x68 && (s.stack (48+0x68)).isSome) &&
      (inFrame a s 0xa0 && (s.stack (48+0xa0)).isSome) &&
      (loadHeap a s (s.slot 0x68 + s.slot 0xa0) true).isSome &&
      (inFrame a s 0x48 && (s.stack (48+0x48)).isSome) &&
      (inFrame a s 0x48 && (s.stack (48+0x48)).isSome) &&
      (inFrame a s 0x50 && (s.stack (48+0x50)).isSome) &&
      inFrame a s 0x20 &&
      (inFrame a s 0x58 && (s.stack (48+0x58)).isSome) &&
      inFrame a s 0x28 &&
      (inFrame a s 0x20 && true) &&
      (loadHeap a s (hl a s) false).isSome &&
      (inFrame a s 0x28 && true) &&
      (loadHeap a s (hu a s) false).isSome &&
      (loadHeap a s (s.r .r10 + 8) false).isSome &&
      (loadHeap a s (s.r .r10) false).isSome) := by rfl

private theorem stack_eq (a : Call) (s : Cpu) :
    (tick a 0x887 s).stack =
      fun i => if i == 48+0x28 then some (hu a s) else
        if i == 48+0x20 then some (hl a s) else s.stack i := by rfl

private theorem pc_eq (a : Call) (s : Cpu) : (tick a 0x887 s).pc = 0x8ec := by rfl
private theorem scratch_eq (a : Call) (s : Cpu) : (tick a 0x887 s).scratch = s.scratch := by rfl
private theorem ret_eq (a : Call) (s : Cpu) : (tick a 0x887 s).returned = s.returned := by rfl
private theorem rsp_eq (a : Call) (s : Cpu) : (tick a 0x887 s).r .rsp = s.r .rsp := by rfl
private theorem rbp_eq (a : Call) (s : Cpu) : (tick a 0x887 s).r .rbp = s.r .rbp := by rfl
private theorem r10_eq (a : Call) (s : Cpu) : (tick a 0x887 s).r .r10 = s.r .r10 := by rfl
private theorem r11_eq (a : Call) (s : Cpu) : (tick a 0x887 s).r .r11 = s.r .r11 := by rfl
private theorem r12_eq (a : Call) (s : Cpu) :
    (tick a 0x887 s).r .r12 = (loadHeap a s (s.r .r10) false).getD 0 := by rfl
private theorem r8_eq (a : Call) (s : Cpu) :
    (tick a 0x887 s).r .r8 = (loadHeap a s (s.r .r10 + 8) false).getD 0 := by rfl
private theorem r9_eq (a : Call) (s : Cpu) :
    (tick a 0x887 s).r .r9 =
      (loadHeap a s (hl a s) false).getD 0 &&& (loadHeap a s (hu a s) false).getD 0 := by rfl
private theorem slot20 (a : Call) (s : Cpu) :
    (tick a 0x887 s).stack (48+0x20) = some (hl a s) := by rfl
private theorem slot28 (a : Call) (s : Cpu) :
    (tick a 0x887 s).stack (48+0x28) = some (hu a s) := by rfl

private theorem stack_ne (a : Call) (s : Cpu) {d : Nat} (h1 : d ≠ 80) (h2 : d ≠ 88) :
    (tick a 0x887 s).stack d = s.stack d := by
  rw [stack_eq]
  have e1 : (d == 48+0x28) = false := beq_eq_false_iff_ne.mpr (by omega)
  have e2 : (d == 48+0x20) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [e1, e2, Bool.false_eq_true, ↓reduceIte]

private theorem has_ne {a : Call} {s : Cpu} {off : Nat} {v : W} (h : Has s off v)
    (h1 : off ≠ 0x20) (h2 : off ≠ 0x28) : Has (tick a 0x887 s) off v := by
  unfold Has
  rw [stack_ne a s (d := 48+off) (by omega) (by omega)]
  exact h

private theorem wh_add (x y : Nat) : (w x : W) + w y = w (x + y) := (BitVec.ofNat_add x y).symm
private theorem wh_mul (x y : Nat) : (w x : W) * w y = w (x * y) := (BitVec.ofNat_mul x y).symm

private theorem wh_low (b : UInt8) : byteW b &&& 15 = w (lowBucket b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (15:W).toNat = 2^4-1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp [byteW, lowBucket, w,
    Nat.mod_eq_of_lt (show b.toNat < 2^64 by have := b.toBitVec.isLt; change b.toNat < 256 at this; omega)]
  omega

private theorem wh_high (b : UInt8) : byteW b >>> 4 = w (highBucket b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 256 := b.toBitVec.isLt
  simp [BitVec.toNat_ushiftRight, byteW, highBucket, Nat.shiftRight_eq_div_pow, w]
  omega

private theorem hl_eq {a : Call} {s : Cpu} {b : UInt8}
    (hbv : hb a s = byteW b) (p : s.slot 0x48 = w a.pitch) (base : s.slot 0x50 = a.base) :
    hl a s = lowAddr a b := by
  unfold hl lowAddr
  rw [hbv, p, base, wh_low, wh_mul]

private theorem hu_eq {a : Call} {s : Cpu} {b : UInt8}
    (hbv : hb a s = byteW b) (p : s.slot 0x48 = w a.pitch)
    (hi : s.slot 0x58 = a.base + w (16*a.pitch)) :
    hu a s = highAddr a b := by
  unfold hu highAddr
  rw [hbv, p, hi, wh_high, wh_mul, BitVec.add_assoc, wh_add]

private theorem feed_old0 {a : Call} {b : UInt8} {p : Nat} {buf : Buf} {r : Chunk}
    (src : Feed a b p 0 buf r) {t : Cpu} (h : t.scratch = buf) :
    loadHeap a t (a.base + w p) false = some r.v.lo ∧
    loadHeap a t (a.base + w p + 8) false = some r.v.hi := by
  obtain ⟨h1, h2⟩ := src.old t h
  have e1 : a.base + w p + w (16*0) = a.base + w p := by simp
  have e2 : a.base + w p + w (16*0+8) = a.base + w p + 8 := by simp
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨h1, h2⟩

private theorem feed_mask0 {a : Call} {b : UInt8} {p : Nat} {buf : Buf} {r : Chunk}
    (src : Feed a b p 0 buf r) {t : Cpu} (h : t.scratch = buf) :
    ∃ l u : W, loadHeap a t (lowAddr a b) false = some l ∧
      loadHeap a t (highAddr a b) false = some u ∧ matchWord r b (l &&& u) := by
  obtain ⟨l, u, hl', hu', mw⟩ := src.masks t h
  have e1 : lowAddr a b + w (8*0) = lowAddr a b := by simp
  have e2 : highAddr a b + w (8*0) = highAddr a b := by simp
  rw [e1] at hl'
  rw [e2] at hu'
  exact ⟨l, u, hl', hu', mw⟩

private theorem frame_of {a : Call} {s : Cpu} (hs : Frame a s)
    (ok : (tick a 0x887 s).ok = true) : Frame a (tick a 0x887 s) :=
  { ok := ok
    live := by rw [ret_eq]; exact hs.live
    sp := by rw [rsp_eq]; exact hs.sp
    bp := by rw [rbp_eq]; exact hs.bp
    bx := (stack_ne a s (d := 8) (by decide) (by decide)).trans hs.bx
    r12 := (stack_ne a s (d := 16) (by decide) (by decide)).trans hs.r12
    r13 := (stack_ne a s (d := 24) (by decide) (by decide)).trans hs.r13
    r14 := (stack_ne a s (d := 32) (by decide) (by decide)).trans hs.r14
    r15 := (stack_ne a s (d := 40) (by decide) (by decide)).trans hs.r15
    rbp := (stack_ne a s (d := 48) (by decide) (by decide)).trans hs.rbp
    size := by rw [scratch_eq]; exact hs.size
    m := has_ne hs.m (by decide) (by decide)
    n := has_ne hs.n (by decide) (by decide)
    prev := has_ne hs.prev (by decide) (by decide)
    whole := has_ne hs.whole (by decide) (by decide)
    count := has_ne hs.count (by decide) (by decide)
    base := has_ne hs.base (by decide) (by decide)
    yptr := has_ne hs.yptr (by decide) (by decide) }

end WHead

open WHead

private theorem loadHead (laws : MemoryRules) {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} {r : Chunk} (hv : a.valid = true)
    (hs : Base a i p q s) (hy : a.y[i]? = some b) (pos : s.pc = 0x887) (src : Feed a b p 0 s.scratch r) :
    ∃ t, Gap a 1 s t ∧ Buckets a b i p q t ∧ t.scratch = s.scratch ∧ t.pc = 0x8ec ∧
      fits (operands t .head) r b (bits zero) = true := by
  let t := tick a 0x887 s
  have hframe : Frame a s := hs.toRowFrame.toFrame
  have hbyte : loadHeap a s (s.slot 0x68 + s.slot 0xa0) true = some (byteW b) := by
    rw [hs.yptr.val, hs.iter.val]
    exact laws.readY hv s hy
  have hbv : hb a s = byteW b := by
    unfold hb
    rw [hs.yptr.val, hs.iter.val, laws.readY hv s hy]
    rfl
  have hlow : hl a s = lowAddr a b := hl_eq hbv hs.pitch.val hs.base.val
  have hup : hu a s = highAddr a b :=
    hu_eq hbv hs.pitch.val hs.high.val
  obtain ⟨l, u, ll, uu, mw⟩ := feed_mask0 src (t := s) rfl
  obtain ⟨oldLo, oldHi⟩ := feed_old0 src (t := s) rfl
  have i20 : inFrame a s 0x20 = true := by
    simp [inFrame, hframe.sp, hframe.bp]
  have i28 : inFrame a s 0x28 = true := by
    simp [inFrame, hframe.sp, hframe.bp]
  have ok : t.ok = true := by
    dsimp only [t]
    rw [head_ok]
    simp only [hframe.ok,
      ready hframe hs.yptr (by decide),
      ready hframe hs.iter (by decide),
      show (loadHeap a s (s.slot 0x68 + s.slot 0xa0) true).isSome = true from by rw [hbyte]; rfl,
      ready hframe hs.pitch (by decide),
      ready hframe hs.base (by decide),
      i20,
      ready hframe hs.high (by decide),
      i28,
      show (loadHeap a s (hl a s) false).isSome = true from by rw [hlow, ll]; rfl,
      show (loadHeap a s (hu a s) false).isSome = true from by rw [hup, uu]; rfl,
      show (loadHeap a s (s.r .r10 + 8) false).isSome = true from by
        rw [hs.src]; rw [oldHi]; rfl,
      show (loadHeap a s (s.r .r10) false).isSome = true from by
        rw [hs.src]; rw [oldLo]; rfl]
    rfl
  have hin20 : Has t 0x20 (lowAddr a b) := by
    unfold Has
    dsimp only [t]
    rw [slot20, hlow]
  have hin28 : Has t 0x28 (highAddr a b) := by
    unfold Has
    dsimp only [t]
    rw [slot28, hup]
  have hframeT : Frame a t := by
    dsimp only [t]
    exact WHead.frame_of hframe ok
  have hrow : RowFrame a t :=
    { toFrame := hframeT
      dst := has_ne hs.dst (by decide) (by decide)
      pitch := has_ne hs.pitch (by decide) (by decide)
      high := has_ne hs.high (by decide) (by decide) }
  have hbase : Base a i p q t :=
    { toRowFrame := hrow
      iter := has_ne hs.iter (by decide) (by decide)
      pairs := has_ne hs.pairs (by decide) (by decide)
      single := has_ne hs.single (by decide) (by decide)
      lastM := has_ne hs.lastM (by decide) (by decide)
      lastP := has_ne hs.lastP (by decide) (by decide)
      penM := has_ne hs.penM (by decide) (by decide)
      penP := has_ne hs.penP (by decide) (by decide)
      penH := has_ne hs.penH (by decide) (by decide)
      src := (r10_eq a s).trans hs.src
      dstPtr := (r11_eq a s).trans hs.dstPtr }
  have hbuckets : Buckets a b i p q t :=
    { toBase := hbase
      low := hin20
      upper := hin28 }
  have hscratch : t.scratch = s.scratch := by
    dsimp only [t]; exact scratch_eq a s
  have hpc : t.pc = 0x8ec := by
    dsimp only [t]; exact pc_eq a s
  have hadv : advance a s = some t := by
    refine advance_ok hframe pos ?_ ok
    dsimp only [t]
  have hgap : Gap a 1 s t := .quiet (by rw [pos]; rfl) hadv
  have e12 : t.r .r12 = r.v.lo := by
    dsimp only [t]
    rw [r12_eq, hs.src, oldLo]
    rfl
  have e8 : t.r .r8 = r.v.hi := by
    dsimp only [t]
    rw [r8_eq, hs.src, oldHi]
    rfl
  have e9 : t.r .r9 = l &&& u := by
    dsimp only [t]
    rw [r9_eq, hlow, hup, ll, uu]
    rfl
  have hprev : (operands t .head).prev = r.v := by
    show (⟨t.r .r12, t.r .r8⟩ : Planes) = r.v
    rw [e12, e8]
  have hmask : matchWord r b (operands t .head).mask := by
    show matchWord r b (t.r .r9)
    rw [e9]
    exact mw
  have hfit : fits (operands t .head) r b (bits zero) = true :=
    fit src.len hprev hmask rfl rfl
  exact ⟨t, hgap, hbuckets, hscratch, hpc, hfit⟩

namespace WEven

/-! ## The even-word operand block at 0x975 -/

private def rdy (a : Call) (s : Cpu) (d : Nat) : Bool :=
  inFrame a s d && (s.stack (48+d)).isSome

private theorem rdy_true {a : Call} {s : Cpu} {off : Nat} {v : W}
    (h : Frame a s) (hx : Has s off v) (hd : 8 ≤ off ∧ off ≤ 224 ∧ off % 8 = 0) :
    rdy a s off = true := by
  rw [rdy, show s.stack (48+off) = some v from hx]
  simp [inFrame, h.sp, h.bp, hd.1, hd.2.1, hd.2.2]

private def ev (a : Call) (s : Cpu) : Cpu :=
  let s0 := ({s with pc := 2473} : Cpu)
  let s1 := step a s0 (Inst.load false Gpr.rsi ⟨Gpr.rbp, none, (BitVec.ofNat 64 18446744073709551552)⟩)
  let s2 := step a s1 (Inst.reg (X86Inst.shiftImm8 X86_64RegAllocSem.ShiftOp.shl Gpr.rsi 4))
  let s3 := step a s2 (Inst.lea Gpr.r8 ⟨Gpr.rsi, none, (BitVec.ofNat 64 8)⟩)
  let s4 := step a s3 (Inst.reg (X86Inst.movRR Gpr.r9 Gpr.r8))
  let s5 := step a s4 (Inst.reg (X86Inst.shiftImm8 X86_64RegAllocSem.ShiftOp.shl Gpr.r9 1))
  let s6 := step a s5 (Inst.lea Gpr.rdi ⟨Gpr.r9, none, (BitVec.ofNat 64 8)⟩)
  let s7 := step a s6 (Inst.load false Gpr.rdx ⟨Gpr.rbp, none, (BitVec.ofNat 64 18446744073709551584)⟩)
  let s8 := step a s7 (Inst.load false Gpr.r13 ⟨Gpr.rdx, some Gpr.r8, (BitVec.ofNat 64 0)⟩)
  let s9 := step a s8 (Inst.load false Gpr.rdx ⟨Gpr.rbp, none, (BitVec.ofNat 64 18446744073709551576)⟩)
  let s10 := step a s9 (Inst.load false Gpr.r12 ⟨Gpr.rdx, some Gpr.r8, (BitVec.ofNat 64 0)⟩)
  let s11 := step a s10 (Inst.load false Gpr.r8 ⟨Gpr.r10, some Gpr.rdi, (BitVec.ofNat 64 0)⟩)
  let s12 := step a s11 (Inst.load false Gpr.r15 ⟨Gpr.r10, some Gpr.r9, (BitVec.ofNat 64 0)⟩)
  let s13 := step a s12 (Inst.reg (X86Inst.movRR Gpr.rbx Gpr.r13))
  let s14 := step a s13 (Inst.reg (X86Inst.aluRR X86_64RegAllocSem.AluOp.band Gpr.rbx Gpr.r12))
  s14

set_option maxRecDepth 10000 in
private theorem tick975 (a : Call) (s : Cpu) : tick a 0x975 s = ev a s := by rfl

private theorem ok975 (a : Call) (s : Cpu) :
    (ev a s).ok = (s.ok && rdy a s 0x40 && rdy a s 0x20 &&
      (loadHeap a s (s.slot 0x20 + ((s.slot 0x40 <<< 4) + 8)) false).isSome &&
      rdy a s 0x28 &&
      (loadHeap a s (s.slot 0x28 + ((s.slot 0x40 <<< 4) + 8)) false).isSome &&
      (loadHeap a s (s.r .r10 + ((((s.slot 0x40 <<< 4) + 8) <<< 1) + 8)) false).isSome &&
      (loadHeap a s (s.r .r10 + (((s.slot 0x40 <<< 4) + 8) <<< 1)) false).isSome) := by rfl

private theorem rsi975 (a : Call) (s : Cpu) :
    (ev a s).r .rsi = s.slot 0x40 <<< 4 := by rfl

private theorem r8975 (a : Call) (s : Cpu) :
    (ev a s).r .r8 =
      (loadHeap a s (s.r .r10 + ((((s.slot 0x40 <<< 4) + 8) <<< 1) + 8)) false).getD 0 := by rfl

private theorem r9975 (a : Call) (s : Cpu) :
    (ev a s).r .r9 = ((s.slot 0x40 <<< 4) + 8) <<< 1 := by rfl

private theorem rdi975 (a : Call) (s : Cpu) :
    (ev a s).r .rdi = (((s.slot 0x40 <<< 4) + 8) <<< 1) + 8 := by rfl

private theorem r15975 (a : Call) (s : Cpu) :
    (ev a s).r .r15 =
      (loadHeap a s (s.r .r10 + (((s.slot 0x40 <<< 4) + 8) <<< 1)) false).getD 0 := by rfl

private theorem rbx975 (a : Call) (s : Cpu) :
    (ev a s).r .rbx =
      (loadHeap a s (s.slot 0x20 + ((s.slot 0x40 <<< 4) + 8)) false).getD 0 &&&
      (loadHeap a s (s.slot 0x28 + ((s.slot 0x40 <<< 4) + 8)) false).getD 0 := by rfl

private theorem r10975 (a : Call) (s : Cpu) : (ev a s).r .r10 = s.r .r10 := by rfl
private theorem r11975 (a : Call) (s : Cpu) : (ev a s).r .r11 = s.r .r11 := by rfl
private theorem scratch975 (a : Call) (s : Cpu) : (ev a s).scratch = s.scratch := by rfl
private theorem pc975 (a : Call) (s : Cpu) : (ev a s).pc = 0x9a9 := by rfl
private theorem stack975 (a : Call) (s : Cpu) (d : Nat) : (ev a s).stack d = s.stack d := by rfl
private theorem slot975 (a : Call) (s : Cpu) (d : Nat) : (ev a s).slot d = s.slot d := by rfl

/-! ## Address arithmetic -/

private theorem w_add (x y : Nat) : (w x : W) + w y = w (x + y) := (BitVec.ofNat_add x y).symm
private theorem w_mul (x y : Nat) : (w x : W) * w y = w (x * y) := (BitVec.ofNat_mul x y).symm

private theorem w_shl4 (x : Nat) : (w x : W) <<< 4 = w (x * 16) := by
  have h : (w x : W) <<< 4 = w x * w 16 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl
  rw [h, w_mul]

private theorem w_shl1 (x : Nat) : (w x : W) <<< 1 = w (x * 2) := by
  have h : (w x : W) <<< 1 = w x * w 2 := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]; rfl
  rw [h, w_mul]

private theorem w_add8 (x : Nat) : (w x : W) + 8 = w (x + 8) := by
  have h : (8 : W) = w 8 := rfl
  rw [h, w_add]

private theorem A0 (j : Nat) : ((w j : W) <<< 4) = w (16*j) := by
  rw [w_shl4]; congr 1; omega

private theorem A1 (j : Nat) : ((w j : W) <<< 4) + 8 = w (8*(2*j+1)) := by
  rw [w_shl4, w_add8 (j*16)]; congr 1; omega

private theorem A2 (j : Nat) : (w (8*(2*j+1)) : W) <<< 1 = w (16*(2*j+1)) := by
  rw [w_shl1 (8*(2*j+1))]; congr 1; omega

private theorem A3 (j : Nat) : (w (16*(2*j+1)) : W) + 8 = w (16*(2*j+1)+8) :=
  w_add8 (16*(2*j+1))

end WEven

/-! ## The even-word operand load at 0x975 -/

private theorem loadEven {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} {r : Chunk} {j : Nat} {e : W × W}
    (hs : Buckets a b i p q s) (ed : Edge s e) (pair : Has s 0x40 (w j))
    (pos : s.pc = 0x975) (src : Feed a b p (2*j+1) s.scratch r) :
    ∃ t, Gap a 1 s t ∧ Buckets a b i p q t ∧ t.scratch = s.scratch ∧ t.pc = 0x9a9 ∧
      Index t j ∧ t.r .rsi = w (16*j) ∧ Edge t e ∧ fits (operands t .even) r b e = true := by
  obtain ⟨hlo, hhi⟩ := src.old s rfl
  obtain ⟨l, h, hl, hh, hm⟩ := src.masks s rfl
  have ok : (WEven.ev a s).ok = true := by
    rw [WEven.ok975]
    rw [hs.low.val, hs.upper.val, hs.src, pair.val, WEven.A1, WEven.A2, WEven.A3, hl, hh, hhi, hlo]
    rw [WEven.rdy_true hs.toFrame pair (by decide),
      WEven.rdy_true hs.toFrame hs.low (by decide),
      WEven.rdy_true hs.toFrame hs.upper (by decide)]
    simp only [hs.ok, Option.isSome_some, Bool.and_self]
  have step : advance a s = some (WEven.ev a s) :=
    advance_ok hs.toFrame pos (WEven.tick975 a s) ok
  have gap : Gap a 1 s (WEven.ev a s) := Trail.quiet (by rw [pos]; rfl) step
  have buckets : Buckets a b i p q (WEven.ev a s) := {hs with ok := ok}
  have idx : Index (WEven.ev a s) j := by
    refine ⟨?_, ?_, ?_⟩
    · exact pair
    · show (WEven.ev a s).r .r9 = w (16*(2*j+1))
      rw [WEven.r9975, pair.val, WEven.A1, WEven.A2]
    · show (WEven.ev a s).r .rdi = w (16*(2*j+1)+8)
      rw [WEven.rdi975, pair.val, WEven.A1, WEven.A2, WEven.A3]
  have edge : Edge (WEven.ev a s) e := by
    refine ⟨?_, ?_⟩
    · show (WEven.ev a s).stack (48+0x10) = some e.1
      rw [WEven.stack975]; exact ed.edge
    · show (WEven.ev a s).stack (48+0x18) = some e.2
      rw [WEven.stack975]; exact ed.carry
  have rsi : (WEven.ev a s).r .rsi = w (16*j) := by
    rw [WEven.rsi975, pair.val, WEven.A0]
  have hfit : fits (operands (WEven.ev a s) .even) r b e = true := by
    refine fit src.len ?_ ?_ ?_ ?_
    · show (⟨(WEven.ev a s).r .r15, (WEven.ev a s).r .r8⟩ : Planes) = r.v
      rw [WEven.r15975, WEven.r8975, hs.src, pair.val, WEven.A1, WEven.A2, WEven.A3, hhi, hlo]
      rfl
    · show matchWord r b ((WEven.ev a s).r .rbx)
      rw [WEven.rbx975, hs.low.val, hs.upper.val, pair.val, WEven.A1, hl, hh]
      exact hm
    · show (WEven.ev a s).slot 0x10 = e.1
      rw [WEven.slot975]; exact ed.edge.val
    · show (WEven.ev a s).slot 0x18 = e.2
      rw [WEven.slot975]; exact ed.carry.val
  exact ⟨WEven.ev a s, gap, buckets, WEven.scratch975 a s, WEven.pc975 a s, idx, rsi, edge, hfit⟩

namespace WLast

private def inF (a : Call) (s : Cpu) (d : Nat) : Bool :=
  inFrame a s d && (s.stack (48+d)).isSome

private theorem inF_ready {a : Call} {s : Cpu} {off : Nat} {v : W}
    (h : Frame a s) (hx : Has s off v) (hd : 8 ≤ off ∧ off ≤ 224 ∧ off % 8 = 0) :
    inF a s off = true := by
  unfold inF
  exact ready h hx hd

-- Exact execution of the 0xb15 fragment: load the pending pair, then the
-- bucket words selected by the penultimate row, and form the mask.
private def exb (a : Call) (s : Cpu) : Cpu :=
  let s0 := ({s with pc := 0xb4c} : Cpu)
  let s1 := step a s0 (Inst.load false Gpr.rdx ⟨Gpr.rbp, none, -0x20⟩)
  let s2 := step a s1 (Inst.load false Gpr.rcx ⟨Gpr.rbp, none, -0x90⟩)
  let s3 := step a s2 (Inst.load false Gpr.rsi ⟨Gpr.rdx, some Gpr.rcx, 0⟩)
  let s4 := step a s3 (Inst.load false Gpr.rdx ⟨Gpr.rbp, none, -0x28⟩)
  let s5 := step a s4 (Inst.load false Gpr.rcx ⟨Gpr.rbp, none, -0x90⟩)
  let s6 := step a s5 (Inst.load false Gpr.rdi ⟨Gpr.rdx, some Gpr.rcx, 0⟩)
  let s7 := step a s6 (Inst.load false Gpr.rcx ⟨Gpr.rbp, none, -0x80⟩)
  let s8 := step a s7 (Inst.load false Gpr.r8 ⟨Gpr.r10, some Gpr.rcx, 0⟩)
  let s9 := step a s8 (Inst.load false Gpr.rcx ⟨Gpr.rbp, none, -0x88⟩)
  let s10 := step a s9 (Inst.load false Gpr.r12 ⟨Gpr.r10, some Gpr.rcx, 0⟩)
  let s11 := step a s10 (Inst.reg (X86Inst.movRR Gpr.r9 Gpr.rsi))
  let s12 := step a s11 (Inst.reg (X86Inst.aluRR X86_64RegAllocSem.AluOp.band Gpr.r9 Gpr.rdi))
  s12

-- Exact execution of the 0xbe1 fragment, the same shape at the last row.
private def beb (a : Call) (s : Cpu) : Cpu :=
  let s0 := ({s with pc := 0xc10} : Cpu)
  let s1 := step a s0 (Inst.load false Gpr.rdx ⟨Gpr.rbp, none, -0x20⟩)
  let s2 := step a s1 (Inst.load false Gpr.rcx ⟨Gpr.rbp, none, -0x70⟩)
  let s3 := step a s2 (Inst.load false Gpr.rsi ⟨Gpr.rdx, some Gpr.rcx, 0⟩)
  let s4 := step a s3 (Inst.load false Gpr.rdx ⟨Gpr.rbp, none, -0x28⟩)
  let s5 := step a s4 (Inst.load false Gpr.rcx ⟨Gpr.rbp, none, -0x70⟩)
  let s6 := step a s5 (Inst.load false Gpr.rdi ⟨Gpr.rdx, some Gpr.rcx, 0⟩)
  let s7 := step a s6 (Inst.load false Gpr.rcx ⟨Gpr.rbp, none, -0x60⟩)
  let s8 := step a s7 (Inst.load false Gpr.r8 ⟨Gpr.r10, some Gpr.rcx, 8⟩)
  let s9 := step a s8 (Inst.load false Gpr.rcx ⟨Gpr.rbp, none, -0x60⟩)
  let s10 := step a s9 (Inst.load false Gpr.r13 ⟨Gpr.r10, some Gpr.rcx, 0⟩)
  let s11 := step a s10 (Inst.reg (X86Inst.movRR Gpr.r9 Gpr.rsi))
  let s12 := step a s11 (Inst.reg (X86Inst.aluRR X86_64RegAllocSem.AluOp.band Gpr.r9 Gpr.rdi))
  s12

private theorem tick_b15 (a : Call) (s : Cpu) : tick a 0xb15 s = exb a s := by rfl
private theorem tick_be1 (a : Call) (s : Cpu) : tick a 0xbe1 s = beb a s := by rfl

private theorem exb_ok (a : Call) (s : Cpu) :
    (exb a s).ok = (s.ok && inF a s 0x20 && inF a s 0x90 &&
      (loadHeap a s (s.slot 0x20 + s.slot 0x90) false).isSome &&
      inF a s 0x28 && inF a s 0x90 &&
      (loadHeap a s (s.slot 0x28 + s.slot 0x90) false).isSome &&
      inF a s 0x80 && (loadHeap a s (s.r .r10 + s.slot 0x80) false).isSome &&
      inF a s 0x88 && (loadHeap a s (s.r .r10 + s.slot 0x88) false).isSome) := by rfl

private theorem beb_ok (a : Call) (s : Cpu) :
    (beb a s).ok = (s.ok && inF a s 0x20 && inF a s 0x70 &&
      (loadHeap a s (s.slot 0x20 + s.slot 0x70) false).isSome &&
      inF a s 0x28 && inF a s 0x70 &&
      (loadHeap a s (s.slot 0x28 + s.slot 0x70) false).isSome &&
      inF a s 0x60 && (loadHeap a s (s.r .r10 + s.slot 0x60 + 8) false).isSome &&
      inF a s 0x60 && (loadHeap a s (s.r .r10 + s.slot 0x60) false).isSome) := by rfl

private theorem exb_lo (a : Call) (s : Cpu) :
    (exb a s).r .r12 = (loadHeap a s (s.r .r10 + s.slot 0x88) false).getD 0 := by rfl
private theorem exb_hi (a : Call) (s : Cpu) :
    (exb a s).r .r8 = (loadHeap a s (s.r .r10 + s.slot 0x80) false).getD 0 := by rfl
private theorem exb_md (a : Call) (s : Cpu) :
    (exb a s).r .r9 = (loadHeap a s (s.slot 0x20 + s.slot 0x90) false).getD 0 &&&
      (loadHeap a s (s.slot 0x28 + s.slot 0x90) false).getD 0 := by rfl
private theorem exb_r10 (a : Call) (s : Cpu) : (exb a s).r .r10 = s.r .r10 := by rfl
private theorem exb_r11 (a : Call) (s : Cpu) : (exb a s).r .r11 = s.r .r11 := by rfl
private theorem exb_stack (a : Call) (s : Cpu) (d : Nat) : (exb a s).stack d = s.stack d := by rfl
private theorem exb_slot (a : Call) (s : Cpu) (d : Nat) : (exb a s).slot d = s.slot d := by rfl
private theorem exb_scratch (a : Call) (s : Cpu) : (exb a s).scratch = s.scratch := by rfl
private theorem exb_pc (a : Call) (s : Cpu) : (exb a s).pc = 0xb4c := by rfl

private theorem beb_lo (a : Call) (s : Cpu) :
    (beb a s).r .r13 = (loadHeap a s (s.r .r10 + s.slot 0x60) false).getD 0 := by rfl
private theorem beb_hi (a : Call) (s : Cpu) :
    (beb a s).r .r8 = (loadHeap a s (s.r .r10 + s.slot 0x60 + 8) false).getD 0 := by rfl
private theorem beb_md (a : Call) (s : Cpu) :
    (beb a s).r .r9 = (loadHeap a s (s.slot 0x20 + s.slot 0x70) false).getD 0 &&&
      (loadHeap a s (s.slot 0x28 + s.slot 0x70) false).getD 0 := by rfl
private theorem beb_r10 (a : Call) (s : Cpu) : (beb a s).r .r10 = s.r .r10 := by rfl
private theorem beb_r11 (a : Call) (s : Cpu) : (beb a s).r .r11 = s.r .r11 := by rfl
private theorem beb_stack (a : Call) (s : Cpu) (d : Nat) : (beb a s).stack d = s.stack d := by rfl
private theorem beb_slot (a : Call) (s : Cpu) (d : Nat) : (beb a s).slot d = s.slot d := by rfl
private theorem beb_scratch (a : Call) (s : Cpu) : (beb a s).scratch = s.scratch := by rfl
private theorem beb_pc (a : Call) (s : Cpu) : (beb a s).pc = 0xc10 := by rfl

private theorem exb_has {a : Call} {s : Cpu} {off : Nat} {v : W} (h : Has s off v) :
    Has (exb a s) off v := by
  show (exb a s).stack (48+off) = some v
  rw [exb_stack]
  show s.stack (48+off) = some v
  exact h

private theorem w8 (x : W) (n : Nat) : x + w n + 8 = x + w (n+8) := by
  rw [show (8 : W) = w 8 from rfl, BitVec.add_assoc, (BitVec.ofNat_add n 8).symm]

private theorem beb_has {a : Call} {s : Cpu} {off : Nat} {v : W} (h : Has s off v) :
    Has (beb a s) off v := by
  show (beb a s).stack (48+off) = some v
  rw [beb_stack]
  show s.stack (48+off) = some v
  exact h

end WLast

private theorem loadExtra {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} {r : Chunk} {e : W × W} (hs : Buckets a b i p q s)
    (ed : Edge s e) (pos : s.pc = 0xb15) (src : Feed a b p (a.blocks-2) s.scratch r) :
    ∃ t, Gap a 1 s t ∧ Buckets a b i p q t ∧ t.scratch = s.scratch ∧ t.pc = 0xb4c ∧
      Edge t e ∧ fits (operands t .extra) r b e = true := by
  obtain ⟨ol, oh⟩ := src.old s rfl
  obtain ⟨ml, mh, hl, hh, mw⟩ := src.masks s rfl
  have ok : (WLast.exb a s).ok = true := by
    rw [WLast.exb_ok]
    simp only [hs.ok, WLast.inF_ready hs.toFrame hs.low (by decide),
      WLast.inF_ready hs.toFrame hs.penM (by decide),
      WLast.inF_ready hs.toFrame hs.upper (by decide),
      WLast.inF_ready hs.toFrame hs.penH (by decide),
      WLast.inF_ready hs.toFrame hs.penP (by decide),
      hs.low.val, hs.penM.val, hs.upper.val, hs.penH.val, hs.penP.val, hs.src, ol, oh, hl, hh]
    rfl
  have fm : fits (operands (WLast.exb a s) .extra) r b e = true := by
    refine fit (r := r) (b := b) (e := e) (v := operands (WLast.exb a s) .extra) src.len ?_ ?_ ?_ ?_
    · change (⟨(WLast.exb a s).r .r12, (WLast.exb a s).r .r8⟩ : Planes) = r.v
      rw [WLast.exb_lo, WLast.exb_hi, hs.src, hs.penP.val, hs.penH.val, ol, oh]
      rfl
    · change matchWord r b ((WLast.exb a s).r .r9)
      rw [WLast.exb_md, hs.low.val, hs.penM.val, hs.upper.val, hl, hh]
      exact mw
    · change (WLast.exb a s).slot 0x10 = e.1
      rw [WLast.exb_slot]
      exact ed.edge.val
    · change (WLast.exb a s).slot 0x18 = e.2
      rw [WLast.exb_slot]
      exact ed.carry.val
  refine ⟨WLast.exb a s, ?_, {hs with ok := ok}, WLast.exb_scratch a s, WLast.exb_pc a s,
    ⟨WLast.exb_has ed.edge, WLast.exb_has ed.carry⟩, fm⟩
  exact .quiet (by rw [pos]; rfl) (advance_ok hs.toFrame pos (WLast.tick_b15 a s) ok)

private theorem loadTail {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} {r : Chunk} {e : W × W} (hs : Buckets a b i p q s)
    (ed : Edge s e) (pos : s.pc = 0xbe1) (src : Feed a b p (a.blocks-1) s.scratch r) :
    ∃ t, Gap a 1 s t ∧ Buckets a b i p q t ∧ t.scratch = s.scratch ∧ t.pc = 0xc10 ∧
      Edge t e ∧ fits (operands t .tail) r b e = true := by
  obtain ⟨ol, oh⟩ := src.old s rfl
  obtain ⟨ml, mh, hl, hh, mw⟩ := src.masks s rfl
  have ok : (WLast.beb a s).ok = true := by
    rw [WLast.beb_ok]
    simp only [hs.ok, WLast.inF_ready hs.toFrame hs.low (by decide),
      WLast.inF_ready hs.toFrame hs.lastM (by decide),
      WLast.inF_ready hs.toFrame hs.upper (by decide),
      WLast.inF_ready hs.toFrame hs.lastP (by decide),
      hs.low.val, hs.lastM.val, hs.upper.val, hs.lastP.val, hs.src, WLast.w8, ol, oh, hl, hh]
    rfl
  have fm : fits (operands (WLast.beb a s) .tail) r b e = true := by
    refine fit (r := r) (b := b) (e := e) (v := operands (WLast.beb a s) .tail) src.len ?_ ?_ ?_ ?_
    · change (⟨(WLast.beb a s).r .r13, (WLast.beb a s).r .r8⟩ : Planes) = r.v
      rw [WLast.beb_lo, WLast.beb_hi, hs.src, hs.lastP.val, WLast.w8, ol, oh]
      rfl
    · change matchWord r b ((WLast.beb a s).r .r9)
      rw [WLast.beb_md, hs.low.val, hs.lastM.val, hs.upper.val, hl, hh]
      exact mw
    · change (WLast.beb a s).slot 0x10 = e.1
      rw [WLast.beb_slot]
      exact ed.edge.val
    · change (WLast.beb a s).slot 0x18 = e.2
      rw [WLast.beb_slot]
      exact ed.carry.val
  refine ⟨WLast.beb a s, ?_, {hs with ok := ok}, WLast.beb_scratch a s, WLast.beb_pc a s,
    ⟨WLast.beb_has ed.edge, WLast.beb_has ed.carry⟩, fm⟩
  exact .quiet (by rw [pos]; rfl) (advance_ok hs.toFrame pos (WLast.tick_be1 a s) ok)

-- Keep the written buffer abstract across the backedge. Only the
-- scratch and its size matter to the subsequent memory operation.
private def setBuf (s : Cpu) (buf : Buf) : Cpu := {s with scratch := buf}

private theorem setBuf_sc (s : Cpu) (buf : Buf) : (setBuf s buf).scratch = buf := rfl

private theorem sameBuckets {a : Call} {s : Cpu} {b : UInt8} {i p q : Nat}
    (hs : Buckets a b i p q s) (buf : Buf) (sz : buf.size = a.space) :
    Buckets a b i p q (setBuf s buf) := {hs with size := sz}

private theorem storeAt (laws : MemoryRules) {a : Call} (hv : a.valid = true)
    {s : Cpu} {off : Nat} {p : W} (sz : s.scratch.size = a.space)
    (addr : p = a.base + w off) (bound : off+8 ≤ a.space) (v : W) :
    storeHeap a s p v false = setBuf s (writeBytes off v 8 s.scratch) := by
  rw [addr]; exact laws.store hv s sz off v false bound

private def slotIndex (a : Call) (s : Cpu) (d : Nat) : Cpu :=
  {s with r := updateReg s.r .rcx (s.slot d)
          ok := s.ok && (inFrame a s d && (s.stack (48+d)).isSome)}

private theorem slotBuckets {a : Call} {s : Cpu} {b : UInt8} {i p q d : Nat} {v : W}
    (hs : Buckets a b i p q s) (h : Has s d v) (bd : 8 ≤ d ∧ d ≤ 224 ∧ d%8 = 0) :
    Buckets a b i p q (slotIndex a s d) := by
  have ok : (slotIndex a s d).ok = true := by
    simp only [slotIndex,hs.ok,ready hs.toFrame h bd]; rfl
  exact {hs with ok := ok}

private theorem addrSum (x : W) (y z : Nat) : x + w y + w z = x + w (y+z) := by
  rw [BitVec.add_assoc]; exact congrArg (x + ·) (BitVec.ofNat_add y z).symm

private def indexed (a : Call) (s : Cpu) (d : Nat) (reg : Gpr) (disp : W) : Cpu :=
  let t := slotIndex a s d
  storeHeap a t (if disp == 0 then t.r .r11 + t.r .rcx else t.r .r11 + t.r .rcx + disp)
    (t.r reg) false

private theorem indexed_eq (laws : MemoryRules) {a : Call} {s : Cpu} {b : UInt8} {i p q d off j : Nat}
    (hv : a.valid = true) (hs : Buckets a b i p q s) (reg : Gpr) (nr : (reg == .rcx) = false)
    (h : Has s d (w off)) (bd : 8 ≤ d ∧ d ≤ 224 ∧ d%8 = 0)
    (bound : q+off+j+8 ≤ a.space) :
    indexed a s d reg (w j) = setBuf (slotIndex a s d) (writeBytes (q+off+j) (s.r reg) 8 s.scratch) := by
  have eq : (slotIndex a s d).r reg = s.r reg := by simp [slotIndex,updateReg,nr]
  have lo : (slotIndex a s d).r .r11 = a.base + w q := hs.dstPtr
  have idx : (slotIndex a s d).r .rcx = w off := h.val
  unfold indexed; dsimp only
  rw [eq,lo,idx,addrSum,show (if w j == 0 then a.base + w (q + off) else a.base + w (q + off) + w j) =
      a.base + w (q+off+j) from by
        rw [← addrSum a.base (q+off) j]; split
        · rename_i eq; rw [beq_iff_eq.mp eq]; bv_omega
        · rfl]
  rw [storeAt laws hv (slotBuckets hs h bd).size rfl bound]
  rfl

private theorem withPC {a : Call} {s : Cpu} {b : UInt8} {i p q : Nat}
    (hs : Buckets a b i p q s) (pc : Nat) : Buckets a b i p q {s with pc := pc} :=
  {hs with ok := hs.ok}

private theorem indexStep (laws : MemoryRules) {a : Call} {s : Cpu} {b : UInt8} {i p q d off j : Nat}
    (hv : a.valid = true) (hs : Buckets a b i p q s) (reg : Gpr) (nr : (reg == .rcx) = false)
    (h : Has s d (w off)) (bd : 8 ≤ d ∧ d ≤ 224 ∧ d%8 = 0)
    (bound : q+off+j+8 ≤ a.space) :
    let t := indexed a s d reg (w j)
    Buckets a b i p q t ∧ t.scratch = writeBytes (q+off+j) (s.r reg) 8 s.scratch ∧
      t.pc = s.pc ∧ t.r .r8 = s.r .r8 ∧ t.stack = s.stack := by
  dsimp only
  rw [indexed_eq laws hv hs reg nr h bd bound]
  refine ⟨sameBuckets (slotBuckets hs h bd) _ ((laws.size _ _ _ _).trans hs.size),?_,rfl,rfl,rfl⟩
  exact setBuf_sc _ _

private def storeX (a : Call) (s : Cpu) :=
  indexed a (indexed a {s with pc := 0xbe1} 0x88 .rdi (w 0)) 0x80 .r8 (w 0)

private theorem tickStoreExtra (a : Call) (s : Cpu) :
    tick a 0xbce s = if (storeX a s).pc ≤ 0xbce then compact (storeX a s) else storeX a s := by rfl

private theorem storeExtra (laws : MemoryRules) {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} (hv : a.valid = true)
    (hs : Buckets a b i p q s) {v : Planes} {e : W × W}
    (pos : s.pc = 0xbce) (ed : Edge s e) (val : result s .extra = v) (bound : q+16*(a.blocks-2)+16 ≤ a.space) :
    ∃ t, Gap a 1 s t ∧ Buckets a b i p q t ∧ t.pc = 0xbe1 ∧
      t.scratch = putChunk s.scratch q (a.blocks-2) v ∧ Edge t e := by
  have h := withPC hs 0xbe1
  obtain ⟨h₁,m₁,p₁,r₁,k₁⟩ := indexStep laws hv h .rdi (by decide) h.penP (by decide) (j := 0) (by omega)
  obtain ⟨h₂,m₂,p₂,_,k₂⟩ := indexStep laws hv h₁ .r8 (by decide) h₁.penH (by decide) (j := 0) (by omega)
  let t := storeX a s
  have hp : t.pc = 0xbe1 := p₂.trans p₁
  have step : tick a 0xbce s = t := by rw [tickStoreExtra,hp]; rfl
  have mem : t.scratch = putChunk s.scratch q (a.blocks-2) v := by
    unfold t storeX
    rw [m₂,m₁,r₁,← val]; simp only [putChunk,result,Nat.add_zero,Nat.add_assoc]
  have sk : t.stack = s.stack := k₂.trans k₁
  refine ⟨t,.quiet (by rw [pos]; rfl) (advance_ok hs.toFrame pos step h₂.ok),h₂,hp,mem,?_,?_⟩
  · unfold Has; rw [sk]; exact ed.edge
  · unfold Has; rw [sk]; exact ed.carry

-- At the head, the two stores have no index and the loop counter
-- is zeroed after writing the upper plane.
private def lowWrite (a : Call) (s : Cpu) := storeHeap a s (s.r .r11) (s.r .rdi) false
private def highWrite (a : Call) (s : Cpu) := storeHeap a s (s.r .r11 + w 8) (s.r .r8) false
private def initPairs (a : Call) (s : Cpu) : Cpu :=
  {s with r := updateReg s.r .rax 0
          stack := fun k => if k == 48+0x40 then some 0 else s.stack k
          flags := none
          ok := s.ok && inFrame a s 0x40}

private def beginStores (a : Call) (s : Cpu) :=
  highWrite a (lowWrite a {s with pc := 0x961})

private theorem tickHeader (a : Call) (s : Cpu) :
    tick a 0x954 s =
      let t := initPairs a (beginStores a s)
      if t.pc ≤ 0x954 then compact t else t := by rfl

private theorem startPair {a : Call} {s : Cpu} {b : UInt8} {i p q : Nat}
    (hs : Buckets a b i p q s) : Buckets a b i p q (initPairs a s) := by
  have ok : (initPairs a s).ok = true := by
    simp only [initPairs,hs.ok,inFrame,hs.sp,hs.bp,beq_self_eq_true]; rfl
  exact {hs with ok := ok}

private theorem writtenHead (laws : MemoryRules) {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8}
    (hv : a.valid = true) (hs : Buckets a b i p q s) (bound : q+16 ≤ a.space) :
    let t := beginStores a s
    Buckets a b i p q t ∧ t.pc = 0x961 ∧ t.scratch = putChunk s.scratch q 0 (result s .head) ∧
      t.stack = s.stack := by
  have h := withPC hs 0x961
  let buf := writeBytes q (s.r .rdi) 8 s.scratch
  have hu := sameBuckets h buf ((laws.size _ _ _ _).trans hs.size)
  have hi : (setBuf {s with pc := 0x961} buf).r .r11 + w 8 = a.base + w (q+8) :=
    hu.dstPtr ▸ addrSum a.base q 8
  dsimp only [beginStores,lowWrite,highWrite]
  rw [storeAt laws hv h.size h.dstPtr (by omega),storeAt laws hv hu.size hi bound]
  refine ⟨sameBuckets hu _ ((laws.size _ _ _ _).trans hu.size),rfl,?_,rfl⟩
  simp only [setBuf_sc,putChunk,result,buf,Nat.mul_zero,Nat.add_zero]; rfl

private theorem storeHead (laws : MemoryRules) {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} (hv : a.valid = true)
    (hs : Buckets a b i p q s) {v : Planes} {e : W × W}
    (pos : s.pc = 0x954) (ed : Edge s e) (val : result s .head = v) (bound : q+16*0+16 ≤ a.space) :
    ∃ t, Gap a 1 s t ∧ Buckets a b i p q t ∧ t.pc = 0x961 ∧
      t.scratch = putChunk s.scratch q 0 v ∧ Edge t e ∧ Has t 0x40 0 := by
  obtain ⟨h,pc,sc,sk⟩ := writtenHead laws hv hs bound
  have ht := startPair h
  have hp : (initPairs a (beginStores a s)).pc = 0x961 := pc
  have eq : tick a 0x954 s = initPairs a (beginStores a s) := by
    rw [tickHeader]; dsimp only; rw [hp]; rfl
  have st : Edge (beginStores a s) e := by
    constructor <;> unfold Has <;> rw [sk]
    · exact ed.edge
    · exact ed.carry
  rw [val] at sc
  exact ⟨_,.quiet (by rw [pos]; rfl) (advance_ok hs.toFrame pos eq ht.ok),ht,hp,sc,
    ⟨st.edge,st.carry⟩,rfl⟩

private def endStores (a : Call) (s : Cpu) :=
  indexed a (indexed a {s with pc := 0xca6} 0x60 .rsi (w 0)) 0x60 .r8 (w 8)

private theorem writtenTail (laws : MemoryRules) {a : Call} {s : Cpu} {b : UInt8} {i p q : Nat}
    (hv : a.valid = true) (hs : Buckets a b i p q s) (bound : q+16*(a.blocks-1)+16 ≤ a.space) :
    Buckets a b i p q (endStores a s) ∧ (endStores a s).pc = 0xca6 ∧
    (endStores a s).scratch = putChunk s.scratch q (a.blocks-1) (result s .tail) := by
  have h := withPC hs 0xca6
  obtain ⟨h₁,m₁,p₁,r₁,_⟩ := indexStep laws hv h .rsi (by decide) h.lastP (by decide) (j := 0) (by omega)
  obtain ⟨h₂,m₂,p₂,_,_⟩ := indexStep laws hv h₁ .r8 (by decide) h₁.lastP (by decide) (j := 8) (by omega)
  refine ⟨h₂,p₂.trans p₁,?_⟩
  unfold endStores
  rw [m₂,m₁,r₁]; simp only [putChunk,result,Nat.add_zero]

private theorem bufEffects (s : Cpu) (buf : Buf) :
    let t := setBuf s buf
    t.scratch = buf ∧ t.pc = s.pc ∧ t.r = s.r ∧ t.stack = s.stack := ⟨rfl,rfl,rfl,rfl⟩

private def pairWord (a : Call) (s : Cpu) (idx reg : Gpr) (disp : W) :=
  let off := s.r .r11 + s.r idx
  storeHeap a s (if disp == 0 then off else off + disp) (s.r reg) false

private theorem pairWord_eq (laws : MemoryRules) {a : Call} {s : Cpu} {b : UInt8}
    {i p q off disp n : Nat} (hv : a.valid = true) (hs : Buckets a b i p q s)
    (idx reg : Gpr) (h : s.r idx = w off) (addr : n = q+off+disp) (bd : n+8 ≤ a.space) :
    let t := pairWord a s idx reg (w disp)
    Buckets a b i p q t ∧ t.scratch = writeBytes n (s.r reg) 8 s.scratch ∧
      t.pc = s.pc ∧ t.r = s.r ∧ t.stack = s.stack := by
  have eq : (if w disp == 0 then s.r .r11 + s.r idx else s.r .r11 + s.r idx + w disp) =
      a.base + w n := by
    rw [hs.dstPtr,h,addr,addrSum,← addrSum a.base (q+off) disp]
    split
    · rename_i z; rw [beq_iff_eq.mp z]; bv_omega
    · rfl
  dsimp only [pairWord]
  rw [storeAt laws hv hs.size eq bd]
  exact ⟨sameBuckets hs _ ((laws.size _ _ _ _).trans hs.size),bufEffects s _⟩

private def paired (a : Call) (s : Cpu) (reg : Gpr) (disp : Nat) :=
  pairWord a (pairWord a s .r9 reg (w disp)) .rdi .r8 (w disp)

private theorem paired_ok (laws : MemoryRules) {a : Call} {s : Cpu} {b : UInt8}
    {i p q j k disp : Nat} (hv : a.valid = true) (hs : Buckets a b i p q s)
    (idx : Index s j) (reg : Gpr) (addr : 16*k = 16*(2*j+1)+disp)
    (bd : q+16*k+16 ≤ a.space) :
    let t := paired a s reg disp
    Buckets a b i p q t ∧ t.scratch = putChunk s.scratch q k ⟨s.r reg,s.r .r8⟩ ∧
      t.pc = s.pc ∧ t.r = s.r ∧ t.stack = s.stack := by
  obtain ⟨u,mem,pc,regs,sk⟩ := pairWord_eq laws hv hs .r9 reg idx.off
    (n := q+16*k) (disp := disp) (by omega) (by omega)
  obtain ⟨z,mem',pc',regs',sk'⟩ := pairWord_eq laws hv u .rdi .r8 (off := 16*(2*j+1)+8)
    (by rw [regs]; exact idx.plus) (n := q+16*k+8) (disp := disp) (by omega) bd
  refine ⟨z,?_,pc'.trans pc,regs'.trans regs,sk'.trans sk⟩
  dsimp only [paired,putChunk]; rw [mem',mem,regs]

-- The two backedges retain every live register and aligned spill.
private theorem restoredSlot {s : Cpu} {d : Nat} {v : W} (h : Has s d v)
    (ha : (48+d)%8 = 0) (hb : 48+d ≤ 272) : Has (compact s) d v := by
  unfold Has; rw [(compact_preserves s _ ha hb).2]; exact h

private theorem restoredBase {s : Cpu} {a : Call} {i p q : Nat}
    (h : Base a i p q s) : Base a i p q (compact s) := by
  have r := (compact_preserves s 0 (by decide) (by decide)).1
  have fr : Frame a (compact s) :=
    ⟨h.ok,h.live,by rw [r,h.sp],by rw [r,h.bp],
      (compact_preserves s 8 (by decide) (by decide)).2.trans h.bx,
      (compact_preserves s 16 (by decide) (by decide)).2.trans h.r12,
      (compact_preserves s 24 (by decide) (by decide)).2.trans h.r13,
      (compact_preserves s 32 (by decide) (by decide)).2.trans h.r14,
      (compact_preserves s 40 (by decide) (by decide)).2.trans h.r15,
      (compact_preserves s 48 (by decide) (by decide)).2.trans h.rbp,
      h.size,
      restoredSlot h.m (by decide) (by decide),
      restoredSlot h.n (by decide) (by decide),
      restoredSlot h.prev (by decide) (by decide),
      restoredSlot h.whole (by decide) (by decide),
      restoredSlot h.count (by decide) (by decide),
      restoredSlot h.base (by decide) (by decide),
      restoredSlot h.yptr (by decide) (by decide)⟩
  exact ⟨⟨fr,restoredSlot h.dst (by decide) (by decide),restoredSlot h.pitch (by decide) (by decide),
    restoredSlot h.high (by decide) (by decide)⟩,
    restoredSlot h.iter (by decide) (by decide),
    restoredSlot h.pairs (by decide) (by decide),
    restoredSlot h.single (by decide) (by decide),
    restoredSlot h.lastM (by decide) (by decide),
    restoredSlot h.lastP (by decide) (by decide),
    restoredSlot h.penM (by decide) (by decide),
    restoredSlot h.penP (by decide) (by decide),
    restoredSlot h.penH (by decide) (by decide),
    by rw [r,h.src],by rw [r,h.dstPtr]⟩

private def bump (a : Call) (s : Cpu) (d pc : Nat) : Cpu :=
  let x := s.slot d + 1
  {s with pc := pc
          r := updateReg (updateReg s.r .rax (s.slot d)) .rax x
          stack := fun k => if k == 48+d then some x else s.stack k
          ok := s.ok && (inFrame a s d && (s.stack (48+d)).isSome) && inFrame a s d
          flags := none}

private theorem bump_ok {a : Call} {s : Cpu} {d : Nat} {v : W}
    (h : Frame a s) (hx : Has s d v) (hd : 8 ≤ d ∧ d ≤ 224 ∧ d%8 = 0) (pc : Nat) :
    (bump a s d pc).ok = true := by
  simp [bump,h.ok,inFrame,h.bp,h.sp,hd.1,hd.2.1,hd.2.2,show s.stack (48+d) = _ from hx]

private theorem bump_has {a : Call} {s : Cpu} {d j pc : Nat} (hx : Has s d (w j)) :
    Has (bump a s d pc) d (w (j+1)) := by
  simp only [Has,bump,beq_self_eq_true,↓reduceIte,hx.val]
  exact congrArg some (BitVec.ofNat_add j 1).symm

private def swapRows (s : Cpu) :=
  {s with r := updateReg (updateReg (updateReg s.r .r8 (s.r .r10)) .r10 (s.r .r11)) .r11 (s.r .r10)}

private def swapInc (a : Call) (s : Cpu) := bump a (swapRows s) 0xa0 0x870

private theorem swap_ok {a : Call} {s : Cpu} {i p q : Nat} (h : Base a i p q s) :
    Base a (i+1) q p (swapInc a s) := by
  have z : Base a i q p (swapRows s) := {h with src := h.dstPtr, dstPtr := h.src}
  exact {z with ok := bump_ok z.toFrame z.iter (by decide) _,iter := bump_has z.iter}

private def takeJump (a : Call) (s : Cpu) (pc d : Nat) : Cpu :=
  let t := step a s (.reg (.jmpRel32 (BitVec.ofNat 32 d)))
  if t.pc ≤ pc then compact t else t

private def jumpTail (a : Call) (s : Cpu) :=
  takeJump a (bump a (swapRows s) 0xa0 s.pc) 0xc76 4294966218

private theorem jumpTail_eq (a : Call) (s : Cpu) (hp : s.pc = 0xca6) :
    jumpTail a s = compact (swapInc a s) := by
  cases s; dsimp only at hp; subst_vars; rfl

private def rawTail (a : Call) (s : Cpu) :=
  let s1 := step a s (Inst.reg (X86Inst.movRR Gpr.r8 Gpr.r10))
  let s2 := step a s1 (Inst.reg (X86Inst.movRR Gpr.r10 Gpr.r11))
  let s3 := step a s2 (Inst.reg (X86Inst.movRR Gpr.r11 Gpr.r8))
  let s4 := step a s3 (Inst.load false Gpr.rax ⟨Gpr.rbp, none, (BitVec.ofNat 64 18446744073709551456)⟩)
  let s5 := step a s4 (Inst.reg (X86Inst.incReg Gpr.rax))
  let s6 := step a s5 (Inst.store false ⟨Gpr.rbp, none, (BitVec.ofNat 64 18446744073709551456)⟩ Gpr.rax)
  let s7 := step a s6 (Inst.reg (X86Inst.jmpRel32 (BitVec.ofNat 32 4294966218)))
  s7

private def cutTail (a : Call) (s : Cpu) :=
  let t := rawTail a s
  if t.pc ≤ 0xc76 then compact t else t

private theorem cutTail_eq (a : Call) (s : Cpu) : cutTail a s = jumpTail a s := by rfl

private theorem tickTail_eq (a : Call) (s : Cpu) :
    tick a 0xc76 s = cutTail a (endStores a s) := by rfl

private theorem atTail (a : Call) (s : Cpu) :
    tick a 0xc76 s = jumpTail a (endStores a s) := by rw [tickTail_eq,cutTail_eq]

private theorem tickTailSwap (a : Call) (s : Cpu)
    (pc : (endStores a s).pc = 0xca6) : tick a 0xc76 s = compact (swapInc a (endStores a s)) := by
  rw [atTail,jumpTail_eq _ _ pc]

private theorem swap_mem (a : Call) (s : Cpu) :
    (compact (swapInc a s)).scratch = s.scratch := rfl

private theorem storeTail (laws : MemoryRules) {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} (hv : a.valid = true)
    (hs : Buckets a b i p q s) {v : Planes}
    (pos : s.pc = 0xc76) (val : result s .tail = v) (bound : q+16*(a.blocks-1)+16 ≤ a.space) :
    ∃ t, Gap a 1 s t ∧ Base a (i+1) q p t ∧ t.pc = 0x870 ∧
      t.scratch = putChunk s.scratch q (a.blocks-1) v := by
  obtain ⟨h,hp,sc⟩ := writtenTail laws hv hs bound
  have ht := restoredBase (swap_ok h.toBase)
  rw [val] at sc
  exact ⟨_,.quiet (by rw [pos]; rfl) (advance_ok hs.toFrame pos (tickTailSwap a s hp) ht.ok),
    ht,rfl,(swap_mem _ _).trans sc⟩

private def pairStores (a : Call) (s : Cpu) := paired a {s with pc := 0xb05} .rbx 16

private def pairBack (a : Call) (s : Cpu) := compact (bump a s 0x40 0x961)

private def jumpPair (a : Call) (s : Cpu) :=
  takeJump a (bump a s 0x40 s.pc) 0xaeb 4294966876

private theorem jumpPair_eq (a : Call) (s : Cpu) (hp : s.pc = 0xb05) :
    jumpPair a s = pairBack a s := by
  cases s; dsimp only at hp; subst_vars; rfl

private def rawPair (a : Call) (s : Cpu) :=
  let s1 := step a s (Inst.load false Gpr.rax ⟨Gpr.rbp, none, (BitVec.ofNat 64 18446744073709551552)⟩)
  let s2 := step a s1 (Inst.reg (X86Inst.incReg Gpr.rax))
  let s3 := step a s2 (Inst.store false ⟨Gpr.rbp, none, (BitVec.ofNat 64 18446744073709551552)⟩ Gpr.rax)
  let s4 := step a s3 (Inst.reg (X86Inst.jmpRel32 (BitVec.ofNat 32 4294966876)))
  s4

private def cutPair (a : Call) (s : Cpu) :=
  let t := rawPair a s
  if t.pc ≤ 0xaeb then compact t else t

private theorem cutPair_eq (a : Call) (s : Cpu) : cutPair a s = jumpPair a s := by rfl

private theorem tickPair_eq (a : Call) (s : Cpu) :
    tick a 0xaeb s = cutPair a (pairStores a s) := by rfl

private theorem atPair (a : Call) (s : Cpu) :
    tick a 0xaeb s = jumpPair a (pairStores a s) := by rw [tickPair_eq,cutPair_eq]

private theorem afterPair {a : Call} {s : Cpu} {b : UInt8} {i p q j : Nat} {e : W × W}
    (h : Buckets a b i p q s) (count : Has s 0x40 (w j)) (ed : Edge s e) :
    let t := pairBack a s
    Buckets a b i p q t ∧ t.pc = 0x961 ∧ t.scratch = s.scratch ∧ Edge t e ∧ Has t 0x40 (w (j+1)) := by
  have hs : Buckets a b i p q (bump a s 0x40 0x961) := {h with ok := bump_ok h.toFrame count (by decide) _}
  have he : Edge (bump a s 0x40 0x961) e := ⟨ed.edge,ed.carry⟩
  have hc : Has (bump a s 0x40 0x961) 0x40 (w (j+1)) := bump_has count
  exact ⟨⟨restoredBase hs.toBase,restoredSlot hs.low (by decide) (by decide),
    restoredSlot hs.upper (by decide) (by decide)⟩,rfl,rfl,
    ⟨restoredSlot he.edge (by decide) (by decide),restoredSlot he.carry (by decide) (by decide)⟩,
    restoredSlot hc (by decide) (by decide)⟩

private theorem storePair (laws : MemoryRules) {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} (hv : a.valid = true)
    (hs : Buckets a b i p q s) {v : Planes} {j : Nat} {e : W × W}
    (pos : s.pc = 0xaeb) (idx : Index s j) (ed : Edge s e) (val : result s .oddPair = v) (bound : q+16*(2*j+2)+16 ≤ a.space) :
    ∃ t, Gap a 1 s t ∧ Buckets a b i p q t ∧ t.pc = 0x961 ∧
      t.scratch = putChunk s.scratch q (2*j+2) v ∧ Edge t e ∧ Has t 0x40 (w (j+1)) := by
  have h := withPC hs 0xb05
  obtain ⟨hu,sc,pc₁,_,sk⟩ := paired_ok laws hv h (j := j) ⟨idx.pair,idx.off,idx.plus⟩ .rbx (disp := 16) (by omega) bound
  have hp : (pairStores a s).pc = 0xb05 := pc₁
  have hc : Has (pairStores a s) 0x40 (w j) := by unfold Has pairStores; rw [sk]; exact idx.pair
  have he : Edge (pairStores a s) e := by
    constructor <;> unfold Has pairStores <;> rw [sk]
    · exact ed.edge
    · exact ed.carry
  obtain ⟨ht,pc,mem,et,c⟩ := afterPair hu hc he
  have step : tick a 0xaeb s = pairBack a (pairStores a s) := by
    rw [atPair,jumpPair_eq _ _ hp]
  rw [← val]
  exact ⟨_,.quiet (by rw [pos]; rfl) (advance_ok hs.toFrame pos step ht.ok),ht,pc,
    mem.trans sc,et,c⟩

private def oddRead (a : Call) (s : Cpu) : Cpu :=
  let s3 := step a s (Inst.load false Gpr.rdx ⟨Gpr.rbp, none, (BitVec.ofNat 64 18446744073709551584)⟩)
  let s4 := step a s3 (Inst.load false Gpr.r12 ⟨Gpr.rdx, some Gpr.rsi, (BitVec.ofNat 64 16)⟩)
  let s5 := step a s4 (Inst.load false Gpr.rdx ⟨Gpr.rbp, none, (BitVec.ofNat 64 18446744073709551576)⟩)
  let s6 := step a s5 (Inst.load false Gpr.rbx ⟨Gpr.rdx, some Gpr.rsi, (BitVec.ofNat 64 16)⟩)
  let s7 := step a s6 (Inst.load false Gpr.r8 ⟨Gpr.r10, some Gpr.rdi, (BitVec.ofNat 64 16)⟩)
  let s8 := step a s7 (Inst.load false Gpr.r14 ⟨Gpr.r10, some Gpr.r9, (BitVec.ofNat 64 16)⟩)
  let s9 := step a s8 (Inst.reg (X86Inst.movRR Gpr.rsi Gpr.r12))
  let s10 := step a s9 (Inst.reg (X86Inst.aluRR X86_64RegAllocSem.AluOp.band Gpr.rsi Gpr.rbx))
  s10

private def loadL (s : Cpu) := s.slot 0x20 + s.r .rsi + w 16
private def loadH (s : Cpu) := s.slot 0x28 + s.r .rsi + w 16
private def planeL (s : Cpu) := s.r .r10 + s.r .r9 + w 16
private def planeH (s : Cpu) := s.r .r10 + s.r .rdi + w 16

private theorem oddReady (a : Call) (s : Cpu) :
    (oddRead a s).ok = (s.ok && (inFrame a s 0x20 && (s.stack (48+0x20)).isSome) &&
    (loadHeap a s (loadL s) false).isSome && (inFrame a s 0x28 && (s.stack (48+0x28)).isSome) &&
    (loadHeap a s (loadH s) false).isSome && (loadHeap a s (planeH s) false).isSome &&
    (loadHeap a s (planeL s) false).isSome) := by rfl

private theorem oddPrev (a : Call) (s : Cpu) :
    (operands (oddRead a s) .oddPair).prev =
      ⟨(loadHeap a s (planeL s) false).getD 0,(loadHeap a s (planeH s) false).getD 0⟩ := by rfl

private theorem oddMask (a : Call) (s : Cpu) :
    (operands (oddRead a s) .oddPair).mask =
      ((loadHeap a s (loadL s) false).getD 0 &&& (loadHeap a s (loadH s) false).getD 0) := by rfl

private theorem oddTick (a : Call) (s : Cpu) :
    tick a 0xa3f s =
      let t := oddRead a (paired a {s with pc := 0xa69} .r12 0)
      if t.pc ≤ 0xa3f then compact t else t := by rfl

private theorem carryRead {a : Call} {s t : Cpu} {i p q : Nat} {b : UInt8}
    (h : Buckets a b i p q s) (ok : t.ok = true) (live : t.returned = s.returned)
    (sp : t.r .rsp = s.r .rsp) (bp : t.r .rbp = s.r .rbp) (sk : t.stack = s.stack)
    (m : t.scratch = s.scratch) (r10 : t.r .r10 = s.r .r10) (r11 : t.r .r11 = s.r .r11) :
    Buckets a b i p q t := by
  have slot : ∀ {d v}, Has s d v → Has t d v := by
    intro d v hx; unfold Has; rw [sk]; exact hx
  have fr : Frame a t :=
    ⟨ok,live.trans h.live,sp.trans h.sp,bp.trans h.bp,
      by rw [sk,h.bx],by rw [sk,h.r12],by rw [sk,h.r13],by rw [sk,h.r14],by rw [sk,h.r15],
      by rw [sk,h.rbp],by rw [m,h.size],slot h.m,slot h.n,slot h.prev,slot h.whole,
      slot h.count,slot h.base,slot h.yptr⟩
  exact ⟨⟨⟨fr,slot h.dst,slot h.pitch,slot h.high⟩,slot h.iter,slot h.pairs,slot h.single,
    slot h.lastM,slot h.lastP,slot h.penM,slot h.penP,slot h.penH,r10.trans h.src,
    r11.trans h.dstPtr⟩,slot h.low,slot h.upper⟩

private theorem oddPC (a : Call) (s : Cpu) : (oddRead a s).pc = s.pc := rfl
private theorem oddMem (a : Call) (s : Cpu) : (oddRead a s).scratch = s.scratch := rfl

private theorem oddFrame {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8}
    (h : Buckets a b i p q s) (ok : (oddRead a s).ok = true) : Buckets a b i p q (oddRead a s) :=
  carryRead h ok rfl rfl rfl rfl (oddMem _ _) rfl rfl

private theorem oddIndex (a : Call) {s : Cpu} {j : Nat} (idx : Index s j) :
    Index (oddRead a s) j := ⟨idx.pair,idx.off,idx.plus⟩

private theorem advance16 (x : W) (m n : Nat) (e : m+16 = n) :
    x + w m + w 16 = x + w n := by rw [addrSum,e]

private theorem readOdd_ok {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8}
    {r : Chunk} {e : W × W} {j : Nat} (hs : Buckets a b i p q s) (idx : Index s j)
    (ri : s.r .rsi = w (16*j)) (ed : Alt s e) (src : Feed a b p (2*j+2) s.scratch r) :
    let t := oddRead a s
    Buckets a b i p q t ∧ Index t j ∧ Alt t e ∧ fits (operands t .oddPair) r b e = true := by
  obtain ⟨l,h,low,high,mask⟩ := src.masks s rfl
  obtain ⟨lo,hi⟩ := src.old s rfl
  have ml : loadHeap a s (loadL s) false = some l := by
    rw [loadL,hs.low.val,ri,advance16 _ _ (8*(2*j+2)) (by omega)]; exact low
  have mh : loadHeap a s (loadH s) false = some h := by
    rw [loadH,hs.upper.val,ri,advance16 _ _ (8*(2*j+2)) (by omega)]; exact high
  have pl : loadHeap a s (planeL s) false = some r.v.lo := by
    rw [planeL,hs.src,idx.off,advance16 _ _ (16*(2*j+2)) (by omega)]; exact lo
  have ph : loadHeap a s (planeH s) false = some r.v.hi := by
    rw [planeH,hs.src,idx.plus,advance16 _ _ (16*(2*j+2)+8) (by omega)]; exact hi
  have ok : (oddRead a s).ok = true := by
    rw [oddReady,hs.ok,ready hs.toFrame hs.low (by decide),ready hs.toFrame hs.upper (by decide),
      ml,mh,ph,pl]; rfl
  refine ⟨oddFrame hs ok,oddIndex a idx,⟨ed.edge,ed.carry⟩,fit src.len ?_ ?_ ed.edge.val ed.carry.val⟩
  · rw [oddPrev,pl,ph]; rfl
  · rw [oddMask,ml,mh]; exact mask

private theorem loadOdd (laws : MemoryRules) {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} (hv : a.valid = true)
    (hs : Buckets a b i p q s) {r : Chunk} {e : W × W} {j : Nat} {v : Planes}
    (pos : s.pc = 0xa3f) (idx : Index s j) (ri : s.r .rsi = w (16*j)) (ed : Alt s e)
    (val : result s .even = v) (bound : q+16*(2*j+1)+16 ≤ a.space)
    (src : Feed a b p (2*j+2) (putChunk s.scratch q (2*j+1) v) r) :
    ∃ t, Gap a 1 s t ∧ Buckets a b i p q t ∧ t.scratch = putChunk s.scratch q (2*j+1) v ∧
      t.pc = 0xa69 ∧ Index t j ∧ Alt t e ∧ fits (operands t .oddPair) r b e = true := by
  let t := paired a {s with pc := 0xa69} .r12 0
  obtain ⟨ht,sc,pc,reg,sk⟩ := paired_ok laws hv (withPC hs 0xa69) (j := j)
    ⟨idx.pair,idx.off,idx.plus⟩ .r12 (disp := 0) (by omega) bound
  have mem : t.scratch = putChunk s.scratch q (2*j+1) v := by rw [← val]; exact sc
  have here : (oddRead a t).pc = 0xa69 := (oddPC _ _).trans pc
  have step : tick a 0xa3f s = oddRead a t := by
    rw [oddTick]; dsimp only; rw [show (oddRead a (paired a {s with pc := 0xa69} .r12 0)).pc = 0xa69 from here]; rfl
  have atIndex : Index t j := by
    constructor
    · unfold Has t; rw [sk]; exact idx.pair
    · unfold t; rw [reg]; exact idx.off
    · unfold t; rw [reg]; exact idx.plus
  have ae : Alt t e := by
    constructor <;> unfold Has t <;> rw [sk]
    · exact ed.edge
    · exact ed.carry
  obtain ⟨z,iz,az,ok⟩ := readOdd_ok ht atIndex (by rw [reg]; exact ri) ae (r := r) (by rw [mem]; exact src)
  exact ⟨_,.quiet (by rw [pos]; rfl) (advance_ok hs.toFrame pos step z.ok),z,(oddMem _ _).trans mem,here,iz,az,ok⟩

namespace WHits

private theorem step_mov (a : Call) (s : Cpu) (r q : Gpr) :
    step a s (.reg (.movRR r q)) = {s with r := updateReg s.r r (s.r q)} := by rfl

private theorem step_alu (a : Call) (s : Cpu) (op : AluOp) (r q : Gpr) :
    step a s (.reg (.aluRR op r q)) =
      {s with r := updateReg s.r r (evalAluOp op (s.r r) (s.r q)), flags := none} := by rfl

private theorem step_shift (a : Call) (s : Cpu) (op : ShiftOp) (r : Gpr) (n : UInt8) :
    step a s (.reg (.shiftImm8 op r n)) =
      {s with r := updateReg s.r r (evalShiftOp op (s.r r) n.toNat), flags := none} := by rfl

private theorem step_lea (a : Call) (s : Cpu) (dst base idx : Gpr) :
    step a s (.lea dst ⟨base, some idx, 0#64⟩) =
      {s with r := updateReg s.r dst (s.r base + s.r idx)} := by rfl

private theorem step_store_g (a : Call) (s : Cpu) (disp : W) (r : Gpr) :
    step a s (.store false ⟨.rbp, none, disp⟩ r) =
      {s with stack := fun i => if i == 48 + (-disp).toNat then some (s.r r) else s.stack i,
              ok := s.ok && inFrame a s ((-disp).toNat)} := by rfl

private theorem step_load_g (a : Call) (s : Cpu) (disp : W) (r : Gpr) :
    step a s (.load false r ⟨.rbp, none, disp⟩) =
      {s with r := updateReg s.r r (s.slot ((-disp).toNat)),
              ok := s.ok && (inFrame a s ((-disp).toNat) &&
                (s.stack (48 + (-disp).toNat)).isSome)} := by rfl

private theorem d08 : (-(0xfffffffffffffff8#64) : W).toNat = 8 := by decide
private theorem d10 : (-(0xfffffffffffffff0#64) : W).toNat = 16 := by decide
private theorem d18 : (-(0xffffffffffffffe8#64) : W).toNat = 24 := by decide
private theorem d30 : (-(0xffffffffffffffd0#64) : W).toNat = 48 := by decide
private theorem d38 : (-(0xffffffffffffffc8#64) : W).toNat = 56 := by decide

private theorem store8 (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.store false ⟨.rbp, none, 0xfffffffffffffff8#64⟩ r) =
      {s with stack := fun i => if i == 48+8 then some (s.r r) else s.stack i,
              ok := s.ok && inFrame a s 8} := by
  rw [step_store_g, d08]

private theorem store10 (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.store false ⟨.rbp, none, 0xfffffffffffffff0#64⟩ r) =
      {s with stack := fun i => if i == 48+16 then some (s.r r) else s.stack i,
              ok := s.ok && inFrame a s 16} := by
  rw [step_store_g, d10]

private theorem store18 (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.store false ⟨.rbp, none, 0xffffffffffffffe8#64⟩ r) =
      {s with stack := fun i => if i == 48+24 then some (s.r r) else s.stack i,
              ok := s.ok && inFrame a s 24} := by
  rw [step_store_g, d18]

private theorem store30 (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.store false ⟨.rbp, none, 0xffffffffffffffd0#64⟩ r) =
      {s with stack := fun i => if i == 48+48 then some (s.r r) else s.stack i,
              ok := s.ok && inFrame a s 48} := by
  rw [step_store_g, d30]

private theorem store38 (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.store false ⟨.rbp, none, 0xffffffffffffffc8#64⟩ r) =
      {s with stack := fun i => if i == 48+56 then some (s.r r) else s.stack i,
              ok := s.ok && inFrame a s 56} := by
  rw [step_store_g, d38]

private theorem load8 (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.load false r ⟨.rbp, none, 0xfffffffffffffff8#64⟩) =
      {s with r := updateReg s.r r (s.slot 8),
              ok := s.ok && (inFrame a s 8 && (s.stack 56).isSome)} := by
  rw [step_load_g, d08]

private theorem load10 (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.load false r ⟨.rbp, none, 0xfffffffffffffff0#64⟩) =
      {s with r := updateReg s.r r (s.slot 16),
              ok := s.ok && (inFrame a s 16 && (s.stack 64).isSome)} := by
  rw [step_load_g, d10]

private theorem load18 (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.load false r ⟨.rbp, none, 0xffffffffffffffe8#64⟩) =
      {s with r := updateReg s.r r (s.slot 24),
              ok := s.ok && (inFrame a s 24 && (s.stack 72).isSome)} := by
  rw [step_load_g, d18]

private theorem load30 (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.load false r ⟨.rbp, none, 0xffffffffffffffd0#64⟩) =
      {s with r := updateReg s.r r (s.slot 48),
              ok := s.ok && (inFrame a s 48 && (s.stack 96).isSome)} := by
  rw [step_load_g, d30]

private theorem load38 (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.load false r ⟨.rbp, none, 0xffffffffffffffc8#64⟩) =
      {s with r := updateReg s.r r (s.slot 56),
              ok := s.ok && (inFrame a s 56 && (s.stack 104).isSome)} := by
  rw [step_load_g, d38]

private theorem Has.carry {s t : Cpu} {off : Nat} {v : W} (h : Has s off v)
    (stk : t.stack (48+off) = s.stack (48+off)) : Has t off v := by
  unfold Has at h ⊢
  rw [stk]; exact h

private theorem bucketsCarry {a : Call} {b : UInt8} {i p q : Nat} {s t : Cpu}
    (hs : Buckets a b i p q s)
    (ok : t.ok = true) (live : t.returned = none) (scratch : t.scratch = s.scratch)
    (sp : t.r .rsp = s.r .rsp) (bp : t.r .rbp = s.r .rbp)
    (r10 : t.r .r10 = s.r .r10) (r11 : t.r .r11 = s.r .r11)
    (stk : ∀ d, d ∉ [56,64,72,96,104] → t.stack d = s.stack d) :
    Buckets a b i p q t := by
  have hf := hs.toFrame
  have hb := hs.toBase
  exact {
    ok := ok
    live := live
    sp := sp.trans hf.sp
    bp := bp.trans hf.bp
    bx := (stk 8 (by decide)).trans hf.bx
    r12 := (stk 16 (by decide)).trans hf.r12
    r13 := (stk 24 (by decide)).trans hf.r13
    r14 := (stk 32 (by decide)).trans hf.r14
    r15 := (stk 40 (by decide)).trans hf.r15
    rbp := (stk 48 (by decide)).trans hf.rbp
    size := by rw [scratch, hf.size]
    m := Has.carry hf.m (stk _ (by decide))
    n := Has.carry hf.n (stk _ (by decide))
    prev := Has.carry hf.prev (stk _ (by decide))
    whole := Has.carry hf.whole (stk _ (by decide))
    count := Has.carry hf.count (stk _ (by decide))
    base := Has.carry hf.base (stk _ (by decide))
    yptr := Has.carry hf.yptr (stk _ (by decide))
    dst := Has.carry hb.dst (stk _ (by decide))
    pitch := Has.carry hb.pitch (stk _ (by decide))
    high := Has.carry hb.high (stk _ (by decide))
    iter := Has.carry hb.iter (stk _ (by decide))
    pairs := Has.carry hb.pairs (stk _ (by decide))
    single := Has.carry hb.single (stk _ (by decide))
    lastM := Has.carry hb.lastM (stk _ (by decide))
    lastP := Has.carry hb.lastP (stk _ (by decide))
    penM := Has.carry hb.penM (stk _ (by decide))
    penP := Has.carry hb.penP (stk _ (by decide))
    penH := Has.carry hb.penH (stk _ (by decide))
    src := r10.trans hb.src
    dstPtr := r11.trans hb.dstPtr
    low := Has.carry hs.low (stk _ (by decide))
    upper := Has.carry hs.upper (stk _ (by decide)) }
private def opsH : List Inst :=
  [.reg (.movRR .r13 .r8),
   .reg (.aluRR .band .r13 .r9),
   .lea .rdi ⟨.r8, some .r13, 0#64⟩,
   .reg (.movRR .rbx .r12),
   .reg (.aluRR .bor .rbx .r8),
   .reg (.movRR .r12 .rdi),
   .reg (.aluRR .bxor .r12 .r8),
   .reg (.movRR .rdi .r12),
   .reg (.aluRR .bor .rdi .r9),
   .reg (.movRR .r9 .r8),
   .reg (.aluRR .band .r9 .rdi),
   .reg (.movRR .rax .r9),
   .reg (.shiftImm8 .shr .rax 63),
   .store false ⟨.rbp, none, 0xffffffffffffffe8#64⟩ .rax,
   .reg (.movRR .r9 .rbx),
   .reg (.aluRR .band .r9 .rdi),
   .reg (.movRR .rdi .r8),
   .reg (.aluRR .bxor .rdi .r9),
   .reg (.movRR .rsi .rbx),
   .reg (.aluRR .bxor .rsi .r9),
   .reg (.movRR .rax .rdi),
   .reg (.shiftImm8 .shr .rax 63),
   .store false ⟨.rbp, none, 0xfffffffffffffff0#64⟩ .rax,
   .reg (.movRR .r8 .rdi),
   .reg (.shiftImm8 .shl .r8 1),
   .reg (.movRR .rbx .r12),
   .reg (.aluRR .bxor .rbx .r13),
   .reg (.movRR .r9 .r8),
   .reg (.aluRR .band .r9 .rsi),
   .reg (.movRR .rdi .r8),
   .reg (.aluRR .bxor .rdi .rsi),
   .reg (.movRR .r8 .rbx),
   .reg (.aluRR .bor .r8 .r9)]

private def opsE : List Inst :=
  [.reg (.movRR .rax .r8),
   .reg (.aluRR .band .rax .rbx),
   .store false ⟨.rbp, none, 0xfffffffffffffff8#64⟩ .rax,
   .reg (.movRR .rax .r8),
   .load false .rcx ⟨.rbp, none, 0xfffffffffffffff8#64⟩,
   .reg (.aluRR .add .rax .rcx),
   .reg (.movRR .r13 .rax),
   .reg (.movRR .r14 .r15),
   .reg (.aluRR .bor .r14 .r8),
   .reg (.movRR .rax .r13),
   .load false .rcx ⟨.rbp, none, 0xffffffffffffffe8#64⟩,
   .reg (.aluRR .add .rax .rcx),
   .reg (.movRR .r12 .rax),
   .reg (.movRR .r15 .r12),
   .reg (.aluRR .bxor .r15 .r8),
   .reg (.movRR .r12 .r15),
   .reg (.aluRR .bor .r12 .rbx),
   .reg (.movRR .rbx .r8),
   .reg (.aluRR .band .rbx .r12),
   .reg (.movRR .rax .rbx),
   .reg (.shiftImm8 .shr .rax 63),
   .store false ⟨.rbp, none, 0xffffffffffffffd0#64⟩ .rax,
   .reg (.movRR .rbx .r14),
   .reg (.aluRR .band .rbx .r12),
   .reg (.movRR .r12 .r8),
   .reg (.aluRR .bxor .r12 .rbx),
   .reg (.movRR .r13 .r14),
   .reg (.aluRR .bxor .r13 .rbx),
   .reg (.movRR .rax .r12),
   .reg (.shiftImm8 .shr .rax 63),
   .store false ⟨.rbp, none, 0xffffffffffffffc8#64⟩ .rax,
   .reg (.movRR .rbx .r12),
   .reg (.shiftImm8 .shl .rbx 1),
   .reg (.movRR .rax .rbx),
   .load false .rcx ⟨.rbp, none, 0xfffffffffffffff0#64⟩,
   .reg (.aluRR .bor .rax .rcx),
   .reg (.movRR .r8 .rax),
   .reg (.movRR .rax .r15),
   .load false .rcx ⟨.rbp, none, 0xfffffffffffffff8#64⟩,
   .reg (.aluRR .bxor .rax .rcx),
   .reg (.movRR .r14 .rax),
   .reg (.movRR .rbx .r8),
   .reg (.aluRR .band .rbx .r13),
   .reg (.movRR .r12 .r8),
   .reg (.aluRR .bxor .r12 .r13),
   .reg (.movRR .r8 .r14),
   .reg (.aluRR .bor .r8 .rbx)]

private def opsO : List Inst :=
  [.reg (.movRR .r15 .r8),
   .reg (.aluRR .band .r15 .rsi),
   .lea .r12 ⟨.r8, some .r15, 0#64⟩,
   .reg (.movRR .r13 .r14),
   .reg (.aluRR .bor .r13 .r8),
   .reg (.movRR .rax .r12),
   .load false .rcx ⟨.rbp, none, 0xffffffffffffffd0#64⟩,
   .reg (.aluRR .add .rax .rcx),
   .reg (.movRR .rbx .rax),
   .reg (.movRR .r14 .rbx),
   .reg (.aluRR .bxor .r14 .r8),
   .reg (.movRR .rbx .r14),
   .reg (.aluRR .bor .rbx .rsi),
   .reg (.movRR .rsi .r8),
   .reg (.aluRR .band .rsi .rbx),
   .reg (.movRR .rax .rsi),
   .reg (.shiftImm8 .shr .rax 63),
   .store false ⟨.rbp, none, 0xffffffffffffffe8#64⟩ .rax,
   .reg (.movRR .rsi .r13),
   .reg (.aluRR .band .rsi .rbx),
   .reg (.movRR .rbx .r8),
   .reg (.aluRR .bxor .rbx .rsi),
   .reg (.movRR .r12 .r13),
   .reg (.aluRR .bxor .r12 .rsi),
   .reg (.movRR .rax .rbx),
   .reg (.shiftImm8 .shr .rax 63),
   .store false ⟨.rbp, none, 0xfffffffffffffff0#64⟩ .rax,
   .reg (.movRR .rsi .rbx),
   .reg (.shiftImm8 .shl .rsi 1),
   .reg (.movRR .rax .rsi),
   .load false .rcx ⟨.rbp, none, 0xffffffffffffffc8#64⟩,
   .reg (.aluRR .bor .rax .rcx),
   .reg (.movRR .r8 .rax),
   .reg (.movRR .r13 .r14),
   .reg (.aluRR .bxor .r13 .r15),
   .reg (.movRR .rsi .r8),
   .reg (.aluRR .band .rsi .r12),
   .reg (.movRR .rbx .r8),
   .reg (.aluRR .bxor .rbx .r12),
   .reg (.movRR .r8 .r13),
   .reg (.aluRR .bor .r8 .rsi)]

private def opsX : List Inst :=
  [.reg (.movRR .r13 .r8),
   .reg (.aluRR .band .r13 .r9),
   .lea .rsi ⟨.r8, some .r13, 0#64⟩,
   .reg (.movRR .rbx .r12),
   .reg (.aluRR .bor .rbx .r8),
   .reg (.movRR .rax .rsi),
   .load false .rcx ⟨.rbp, none, 0xffffffffffffffe8#64⟩,
   .reg (.aluRR .add .rax .rcx),
   .reg (.movRR .rdi .rax),
   .reg (.movRR .r12 .rdi),
   .reg (.aluRR .bxor .r12 .r8),
   .reg (.movRR .rdi .r12),
   .reg (.aluRR .bor .rdi .r9),
   .reg (.movRR .r9 .r8),
   .reg (.aluRR .band .r9 .rdi),
   .reg (.movRR .rax .r9),
   .reg (.shiftImm8 .shr .rax 63),
   .store false ⟨.rbp, none, 0xffffffffffffffe8#64⟩ .rax,
   .reg (.movRR .r9 .rbx),
   .reg (.aluRR .band .r9 .rdi),
   .reg (.movRR .rdi .r8),
   .reg (.aluRR .bxor .rdi .r9),
   .reg (.movRR .rsi .rbx),
   .reg (.aluRR .bxor .rsi .r9),
   .reg (.movRR .r9 .rdi),
   .reg (.shiftImm8 .shl .r9 1),
   .reg (.movRR .rax .r9),
   .load false .rcx ⟨.rbp, none, 0xfffffffffffffff0#64⟩,
   .reg (.aluRR .bor .rax .rcx),
   .reg (.movRR .r8 .rax),
   .reg (.movRR .rax .rdi),
   .reg (.shiftImm8 .shr .rax 63),
   .store false ⟨.rbp, none, 0xfffffffffffffff0#64⟩ .rax,
   .reg (.movRR .rbx .r12),
   .reg (.aluRR .bxor .rbx .r13),
   .reg (.movRR .r9 .r8),
   .reg (.aluRR .band .r9 .rsi),
   .reg (.movRR .rdi .r8),
   .reg (.aluRR .bxor .rdi .rsi),
   .reg (.movRR .r8 .rbx),
   .reg (.aluRR .bor .r8 .r9)]

private def opsT : List Inst :=
  [.reg (.movRR .r12 .r8),
   .reg (.aluRR .band .r12 .r9),
   .lea .rbx ⟨.r8, some .r12, 0#64⟩,
   .reg (.movRR .rsi .r13),
   .reg (.aluRR .bor .rsi .r8),
   .reg (.movRR .rax .rbx),
   .load false .rcx ⟨.rbp, none, 0xffffffffffffffe8#64⟩,
   .reg (.aluRR .add .rax .rcx),
   .reg (.movRR .rdi .rax),
   .reg (.movRR .rbx .rdi),
   .reg (.aluRR .bxor .rbx .r8),
   .reg (.movRR .rdi .rbx),
   .reg (.aluRR .bor .rdi .r9),
   .reg (.movRR .r9 .rsi),
   .reg (.aluRR .band .r9 .rdi),
   .reg (.movRR .r13 .r8),
   .reg (.aluRR .bxor .r13 .r9),
   .reg (.movRR .rdi .rsi),
   .reg (.aluRR .bxor .rdi .r9),
   .reg (.movRR .r9 .r13),
   .reg (.shiftImm8 .shl .r9 1),
   .reg (.movRR .rax .r9),
   .load false .rcx ⟨.rbp, none, 0xfffffffffffffff0#64⟩,
   .reg (.aluRR .bor .rax .rcx),
   .reg (.movRR .r8 .rax),
   .reg (.movRR .r13 .rbx),
   .reg (.aluRR .bxor .r13 .r12),
   .reg (.movRR .r9 .r8),
   .reg (.aluRR .band .r9 .rdi),
   .reg (.movRR .rsi .r8),
   .reg (.aluRR .bxor .rsi .rdi),
   .reg (.movRR .r8 .r13),
   .reg (.aluRR .bor .r8 .r9)]

private theorem atH : atPC 0x8ec = some ⟨0x8ec, 0x954, opsH⟩ := by rfl

private def bodyH (a : Call) (s : Cpu) : Cpu :=
  List.foldl (step a) {s with pc := 0x954} opsH

private theorem bodyH_pc (a : Call) (s : Cpu) : (bodyH a s).pc = 0x954 := by
  simp [bodyH, opsH, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, store18, store10]

private theorem tickH (a : Call) (s : Cpu) : tick a 0x8ec s = bodyH a s := by
  rw [tick, atH]
  dsimp only [evalCode]
  rw [show (List.foldl (step a) {s with pc := 0x954} opsH).pc = 0x954 from bodyH_pc a s]
  simp [bodyH]

private theorem bodyH_live (a : Call) (s : Cpu) : (bodyH a s).returned = s.returned := by
  simp [bodyH, opsH, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, store18, store10]

private theorem bodyH_scratch (a : Call) (s : Cpu) : (bodyH a s).scratch = s.scratch := by
  simp [bodyH, opsH, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, store18, store10]

private theorem bodyH_sp (a : Call) (s : Cpu) : (bodyH a s).r .rsp = s.r .rsp := by
  simp [bodyH, opsH, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, store18, store10, updateReg]

private theorem bodyH_bp (a : Call) (s : Cpu) : (bodyH a s).r .rbp = s.r .rbp := by
  simp [bodyH, opsH, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, store18, store10, updateReg]

private theorem bodyH_r10 (a : Call) (s : Cpu) : (bodyH a s).r .r10 = s.r .r10 := by
  simp [bodyH, opsH, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, store18, store10, updateReg]

private theorem bodyH_r11 (a : Call) (s : Cpu) : (bodyH a s).r .r11 = s.r .r11 := by
  simp [bodyH, opsH, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, store18, store10, updateReg]

private theorem bodyH_ok {a : Call} {s : Cpu} (h : Frame a s) : (bodyH a s).ok = true := by
  rw [show (bodyH a s).ok = (s.ok && inFrame a s 24 && inFrame a s 16) from by
    simp [bodyH, opsH, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
      step_lea, store18, store10, inFrame, updateReg]]
  rw [h.ok]
  simp [inFrame, h.sp, h.bp]

private theorem bodyH_stack (a : Call) (s : Cpu) :
    ∀ d, d ∉ [56,64,72,96,104] → (bodyH a s).stack d = s.stack d := by
  intro d hd
  have h72 : d ≠ 72 := by intro e; subst e; exact hd (by decide)
  have h64 : d ≠ 64 := by intro e; subst e; exact hd (by decide)
  simp [bodyH, opsH, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, store18, store10, h72, h64]

private theorem bodyH_slot10 (a : Call) (s : Cpu) :
    Has (bodyH a s) 0x10 ((bodyH a s).slot 0x10) := by
  unfold Has Cpu.slot
  simp [bodyH, opsH, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, store18, store10]

private theorem bodyH_slot18 (a : Call) (s : Cpu) :
    Has (bodyH a s) 0x18 ((bodyH a s).slot 0x18) := by
  unfold Has Cpu.slot
  simp [bodyH, opsH, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, store18, store10]

private theorem atE : atPC 0x9a9 = some ⟨0x9a9, 0xa3f, opsE⟩ := by rfl

private def bodyE (a : Call) (s : Cpu) : Cpu :=
  List.foldl (step a) {s with pc := 0xa3f} opsE

private theorem bodyE_pc (a : Call) (s : Cpu) : (bodyE a s).pc = 0xa3f := by
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10]

private theorem tickE (a : Call) (s : Cpu) : tick a 0x9a9 s = bodyE a s := by
  rw [tick, atE]
  dsimp only [evalCode]
  rw [show (List.foldl (step a) {s with pc := 0xa3f} opsE).pc = 0xa3f from bodyE_pc a s]
  simp [bodyE]

private theorem bodyE_live (a : Call) (s : Cpu) : (bodyE a s).returned = s.returned := by
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10]

private theorem bodyE_scratch (a : Call) (s : Cpu) : (bodyE a s).scratch = s.scratch := by
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10]

private theorem bodyE_sp (a : Call) (s : Cpu) : (bodyE a s).r .rsp = s.r .rsp := by
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10, updateReg]

private theorem bodyE_bp (a : Call) (s : Cpu) : (bodyE a s).r .rbp = s.r .rbp := by
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10, updateReg]

private theorem bodyE_r10 (a : Call) (s : Cpu) : (bodyE a s).r .r10 = s.r .r10 := by
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10, updateReg]

private theorem bodyE_r11 (a : Call) (s : Cpu) : (bodyE a s).r .r11 = s.r .r11 := by
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10, updateReg]

private theorem bodyE_r9 (a : Call) (s : Cpu) : (bodyE a s).r .r9 = s.r .r9 := by
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10, updateReg]

private theorem bodyE_rdi (a : Call) (s : Cpu) : (bodyE a s).r .rdi = s.r .rdi := by
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10, updateReg]

private theorem bodyE_rsi (a : Call) (s : Cpu) : (bodyE a s).r .rsi = s.r .rsi := by
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10, updateReg]

private theorem bodyE_ok {a : Call} {s : Cpu} {e : W × W} (h : Frame a s) (ed : Edge s e) :
    (bodyE a s).ok = true := by
  have h10 : s.stack (48+0x10) = some e.1 := ed.edge
  have h18 : s.stack (48+0x18) = some e.2 := ed.carry
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10, inFrame, updateReg,
    h.ok, h.sp, h.bp, h10, h18]

private theorem bodyE_stack (a : Call) (s : Cpu) :
    ∀ d, d ∉ [56,64,72,96,104] → (bodyE a s).stack d = s.stack d := by
  intro d hd
  have h56 : d ≠ 56 := by intro e; subst e; exact hd (by decide)
  have h96 : d ≠ 96 := by intro e; subst e; exact hd (by decide)
  have h104 : d ≠ 104 := by intro e; subst e; exact hd (by decide)
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10, h56, h96, h104]

private theorem bodyE_slot38 (a : Call) (s : Cpu) :
    Has (bodyE a s) 0x38 ((bodyE a s).slot 0x38) := by
  unfold Has Cpu.slot
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10]

private theorem bodyE_slot30 (a : Call) (s : Cpu) :
    Has (bodyE a s) 0x30 ((bodyE a s).slot 0x30) := by
  unfold Has Cpu.slot
  simp [bodyE, opsE, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    store8, load8, load18, store30, store38, load10]

private theorem atO : atPC 0xa69 = some ⟨0xa69, 0xaeb, opsO⟩ := by rfl

private def bodyO (a : Call) (s : Cpu) : Cpu :=
  List.foldl (step a) {s with pc := 0xaeb} opsO

private theorem bodyO_pc (a : Call) (s : Cpu) : (bodyO a s).pc = 0xaeb := by
  simp [bodyO, opsO, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load30, load38, store18, store10]

private theorem tickO (a : Call) (s : Cpu) : tick a 0xa69 s = bodyO a s := by
  rw [tick, atO]
  dsimp only [evalCode]
  rw [show (List.foldl (step a) {s with pc := 0xaeb} opsO).pc = 0xaeb from bodyO_pc a s]
  simp [bodyO]

private theorem bodyO_live (a : Call) (s : Cpu) : (bodyO a s).returned = s.returned := by
  simp [bodyO, opsO, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load30, load38, store18, store10]

private theorem bodyO_scratch (a : Call) (s : Cpu) : (bodyO a s).scratch = s.scratch := by
  simp [bodyO, opsO, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load30, load38, store18, store10]

private theorem bodyO_sp (a : Call) (s : Cpu) : (bodyO a s).r .rsp = s.r .rsp := by
  simp [bodyO, opsO, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load30, load38, store18, store10, updateReg]

private theorem bodyO_bp (a : Call) (s : Cpu) : (bodyO a s).r .rbp = s.r .rbp := by
  simp [bodyO, opsO, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load30, load38, store18, store10, updateReg]

private theorem bodyO_r10 (a : Call) (s : Cpu) : (bodyO a s).r .r10 = s.r .r10 := by
  simp [bodyO, opsO, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load30, load38, store18, store10, updateReg]

private theorem bodyO_r11 (a : Call) (s : Cpu) : (bodyO a s).r .r11 = s.r .r11 := by
  simp [bodyO, opsO, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load30, load38, store18, store10, updateReg]

private theorem bodyO_r9 (a : Call) (s : Cpu) : (bodyO a s).r .r9 = s.r .r9 := by
  simp [bodyO, opsO, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load30, load38, store18, store10, updateReg]

private theorem bodyO_rdi (a : Call) (s : Cpu) : (bodyO a s).r .rdi = s.r .rdi := by
  simp [bodyO, opsO, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load30, load38, store18, store10, updateReg]

private theorem bodyO_ok {a : Call} {s : Cpu} {e : W × W} (h : Frame a s) (ed : Alt s e) :
    (bodyO a s).ok = true := by
  have h38 : s.stack (48+0x38) = some e.1 := ed.edge
  have h30 : s.stack (48+0x30) = some e.2 := ed.carry
  simp [bodyO, opsO, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load30, load38, store18, store10, inFrame, updateReg, h.ok, h.sp, h.bp, h38, h30]

private theorem bodyO_stack (a : Call) (s : Cpu) :
    ∀ d, d ∉ [56,64,72,96,104] → (bodyO a s).stack d = s.stack d := by
  intro d hd
  have h72 : d ≠ 72 := by intro e; subst e; exact hd (by decide)
  have h64 : d ≠ 64 := by intro e; subst e; exact hd (by decide)
  simp [bodyO, opsO, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load30, load38, store18, store10, h72, h64]

private theorem bodyO_slot10 (a : Call) (s : Cpu) :
    Has (bodyO a s) 0x10 ((bodyO a s).slot 0x10) := by
  unfold Has Cpu.slot
  simp [bodyO, opsO, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load30, load38, store18, store10]

private theorem bodyO_slot18 (a : Call) (s : Cpu) :
    Has (bodyO a s) 0x18 ((bodyO a s).slot 0x18) := by
  unfold Has Cpu.slot
  simp [bodyO, opsO, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load30, load38, store18, store10]

private theorem atX : atPC 0xb4c = some ⟨0xb4c, 0xbce, opsX⟩ := by rfl

private def bodyX (a : Call) (s : Cpu) : Cpu :=
  List.foldl (step a) {s with pc := 0xbce} opsX

private theorem bodyX_pc (a : Call) (s : Cpu) : (bodyX a s).pc = 0xbce := by
  simp [bodyX, opsX, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, store18, store10]

private theorem tickX (a : Call) (s : Cpu) : tick a 0xb4c s = bodyX a s := by
  rw [tick, atX]
  dsimp only [evalCode]
  rw [show (List.foldl (step a) {s with pc := 0xbce} opsX).pc = 0xbce from bodyX_pc a s]
  simp [bodyX]

private theorem bodyX_live (a : Call) (s : Cpu) : (bodyX a s).returned = s.returned := by
  simp [bodyX, opsX, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, store18, store10]

private theorem bodyX_scratch (a : Call) (s : Cpu) : (bodyX a s).scratch = s.scratch := by
  simp [bodyX, opsX, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, store18, store10]

private theorem bodyX_sp (a : Call) (s : Cpu) : (bodyX a s).r .rsp = s.r .rsp := by
  simp [bodyX, opsX, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, store18, store10, updateReg]

private theorem bodyX_bp (a : Call) (s : Cpu) : (bodyX a s).r .rbp = s.r .rbp := by
  simp [bodyX, opsX, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, store18, store10, updateReg]

private theorem bodyX_r10 (a : Call) (s : Cpu) : (bodyX a s).r .r10 = s.r .r10 := by
  simp [bodyX, opsX, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, store18, store10, updateReg]

private theorem bodyX_r11 (a : Call) (s : Cpu) : (bodyX a s).r .r11 = s.r .r11 := by
  simp [bodyX, opsX, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, store18, store10, updateReg]

private theorem bodyX_ok {a : Call} {s : Cpu} {e : W × W} (h : Frame a s) (ed : Edge s e) :
    (bodyX a s).ok = true := by
  have h10 : s.stack (48+0x10) = some e.1 := ed.edge
  have h18 : s.stack (48+0x18) = some e.2 := ed.carry
  simp [bodyX, opsX, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, store18, store10, inFrame, updateReg, h.ok, h.sp, h.bp, h10, h18]

private theorem bodyX_stack (a : Call) (s : Cpu) :
    ∀ d, d ∉ [56,64,72,96,104] → (bodyX a s).stack d = s.stack d := by
  intro d hd
  have h72 : d ≠ 72 := by intro e; subst e; exact hd (by decide)
  have h64 : d ≠ 64 := by intro e; subst e; exact hd (by decide)
  simp [bodyX, opsX, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, store18, store10, h72, h64]

private theorem bodyX_slot10 (a : Call) (s : Cpu) :
    Has (bodyX a s) 0x10 ((bodyX a s).slot 0x10) := by
  unfold Has Cpu.slot
  simp [bodyX, opsX, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, store18, store10]

private theorem bodyX_slot18 (a : Call) (s : Cpu) :
    Has (bodyX a s) 0x18 ((bodyX a s).slot 0x18) := by
  unfold Has Cpu.slot
  simp [bodyX, opsX, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, store18, store10]

private theorem atT : atPC 0xc10 = some ⟨0xc10, 0xc76, opsT⟩ := by rfl

private def bodyT (a : Call) (s : Cpu) : Cpu :=
  List.foldl (step a) {s with pc := 0xc76} opsT

private theorem bodyT_pc (a : Call) (s : Cpu) : (bodyT a s).pc = 0xc76 := by
  simp [bodyT, opsT, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10]

private theorem tickT (a : Call) (s : Cpu) : tick a 0xc10 s = bodyT a s := by
  rw [tick, atT]
  dsimp only [evalCode]
  rw [show (List.foldl (step a) {s with pc := 0xc76} opsT).pc = 0xc76 from bodyT_pc a s]
  simp [bodyT]

private theorem bodyT_live (a : Call) (s : Cpu) : (bodyT a s).returned = s.returned := by
  simp [bodyT, opsT, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10]

private theorem bodyT_scratch (a : Call) (s : Cpu) : (bodyT a s).scratch = s.scratch := by
  simp [bodyT, opsT, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10]

private theorem bodyT_sp (a : Call) (s : Cpu) : (bodyT a s).r .rsp = s.r .rsp := by
  simp [bodyT, opsT, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, updateReg]

private theorem bodyT_bp (a : Call) (s : Cpu) : (bodyT a s).r .rbp = s.r .rbp := by
  simp [bodyT, opsT, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, updateReg]

private theorem bodyT_r10 (a : Call) (s : Cpu) : (bodyT a s).r .r10 = s.r .r10 := by
  simp [bodyT, opsT, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, updateReg]

private theorem bodyT_r11 (a : Call) (s : Cpu) : (bodyT a s).r .r11 = s.r .r11 := by
  simp [bodyT, opsT, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, updateReg]

private theorem bodyT_ok {a : Call} {s : Cpu} {e : W × W} (h : Frame a s) (ed : Edge s e) :
    (bodyT a s).ok = true := by
  have h10 : s.stack (48+0x10) = some e.1 := ed.edge
  have h18 : s.stack (48+0x18) = some e.2 := ed.carry
  simp [bodyT, opsT, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10, inFrame, updateReg, h.ok, h.sp, h.bp, h10, h18]

private theorem bodyT_stack (a : Call) (s : Cpu) :
    ∀ d, (bodyT a s).stack d = s.stack d := by
  intro d
  simp [bodyT, opsT, List.foldl_cons, List.foldl_nil, step_mov, step_alu, step_shift,
    step_lea, load18, load10]

end WHits

open WHits

private theorem hitHead {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} {r : Chunk} (hs : Buckets a b i p q s)
    (pos : s.pc = 0x8ec)
    (ok : fits (operands s .head) r b (bits zero) = true) :
    ∃ t v e', Trail a 1 s t [tok r b (bits zero) v (some e')] ∧
      Buckets a b i p q t ∧ t.scratch = s.scratch ∧ t.pc = 0x954 ∧ result t .head = v ∧ Edge t e' := by
  have tick := tickH a s
  have okT : (bodyH a s).ok = true := bodyH_ok hs.toFrame
  have step : advance a s = some (bodyH a s) := advance_ok hs.toFrame pos tick okT
  have buck := bucketsCarry hs okT ((bodyH_live a s).trans hs.toFrame.live) (bodyH_scratch a s)
    (bodyH_sp a s) (bodyH_bp a s) (bodyH_r10 a s) (bodyH_r11 a s) (bodyH_stack a s)
  refine ⟨bodyH a s, result (bodyH a s) .head,
    ((bodyH a s).slot 0x10, (bodyH a s).slot 0x18), ?_, buck, bodyH_scratch a s,
    bodyH_pc a s, rfl, ?_⟩
  · exact Trail.hit .head r b (bits zero) pos ok step
  · exact ⟨bodyH_slot10 a s, bodyH_slot18 a s⟩
private theorem hitEven {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} {r : Chunk} {j : Nat} {e : W × W}
    (hs : Buckets a b i p q s) (pos : s.pc = 0x9a9) (idx : Index s j)
    (ri : s.r .rsi = w (16*j)) (ed : Edge s e) (ok : fits (operands s .even) r b e = true) :
    ∃ t v e', Trail a 1 s t [tok r b e v (some e')] ∧
      Buckets a b i p q t ∧ t.scratch = s.scratch ∧ t.pc = 0xa3f ∧ result t .even = v ∧
      Index t j ∧ t.r .rsi = w (16*j) ∧ Alt t e' := by
  have tick := tickE a s
  have okT : (bodyE a s).ok = true := bodyE_ok hs.toFrame ed
  have step : advance a s = some (bodyE a s) := advance_ok hs.toFrame pos tick okT
  have buck := bucketsCarry hs okT ((bodyE_live a s).trans hs.toFrame.live) (bodyE_scratch a s)
    (bodyE_sp a s) (bodyE_bp a s) (bodyE_r10 a s) (bodyE_r11 a s) (bodyE_stack a s)
  have idxT : Index (bodyE a s) j :=
    { pair := Has.carry idx.pair (bodyE_stack a s (48+0x40) (by decide))
      off := (bodyE_r9 a s).trans idx.off
      plus := (bodyE_rdi a s).trans idx.plus }
  refine ⟨bodyE a s, result (bodyE a s) .even,
    ((bodyE a s).slot 0x38, (bodyE a s).slot 0x30), ?_, buck, bodyE_scratch a s,
    bodyE_pc a s, rfl, idxT, (bodyE_rsi a s).trans ri, ?_⟩
  · exact Trail.hit .even r b e pos ok step
  · exact ⟨bodyE_slot38 a s, bodyE_slot30 a s⟩
private theorem hitOdd {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} {r : Chunk} {j : Nat} {e : W × W}
    (hs : Buckets a b i p q s) (pos : s.pc = 0xa69) (idx : Index s j) (ed : Alt s e)
    (ok : fits (operands s .oddPair) r b e = true) :
    ∃ t v e', Trail a 1 s t [tok r b e v (some e')] ∧
      Buckets a b i p q t ∧ t.scratch = s.scratch ∧ t.pc = 0xaeb ∧ result t .oddPair = v ∧
      Index t j ∧ Edge t e' := by
  have tick := tickO a s
  have okT : (bodyO a s).ok = true := bodyO_ok hs.toFrame ed
  have step : advance a s = some (bodyO a s) := advance_ok hs.toFrame pos tick okT
  have buck := bucketsCarry hs okT ((bodyO_live a s).trans hs.toFrame.live) (bodyO_scratch a s)
    (bodyO_sp a s) (bodyO_bp a s) (bodyO_r10 a s) (bodyO_r11 a s) (bodyO_stack a s)
  have idxT : Index (bodyO a s) j :=
    { pair := Has.carry idx.pair (bodyO_stack a s (48+0x40) (by decide))
      off := (bodyO_r9 a s).trans idx.off
      plus := (bodyO_rdi a s).trans idx.plus }
  refine ⟨bodyO a s, result (bodyO a s) .oddPair,
    ((bodyO a s).slot 0x10, (bodyO a s).slot 0x18), ?_, buck, bodyO_scratch a s,
    bodyO_pc a s, rfl, idxT, ?_⟩
  · exact Trail.hit .oddPair r b e pos ok step
  · exact ⟨bodyO_slot10 a s, bodyO_slot18 a s⟩
private theorem hitExtra {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} {r : Chunk} {e : W × W}
    (hs : Buckets a b i p q s) (pos : s.pc = 0xb4c) (ed : Edge s e)
    (ok : fits (operands s .extra) r b e = true) :
    ∃ t v e', Trail a 1 s t [tok r b e v (some e')] ∧
      Buckets a b i p q t ∧ t.scratch = s.scratch ∧ t.pc = 0xbce ∧ result t .extra = v ∧
      Edge t e' := by
  have tick := tickX a s
  have okT : (bodyX a s).ok = true := bodyX_ok hs.toFrame ed
  have step : advance a s = some (bodyX a s) := advance_ok hs.toFrame pos tick okT
  have buck := bucketsCarry hs okT ((bodyX_live a s).trans hs.toFrame.live) (bodyX_scratch a s)
    (bodyX_sp a s) (bodyX_bp a s) (bodyX_r10 a s) (bodyX_r11 a s) (bodyX_stack a s)
  refine ⟨bodyX a s, result (bodyX a s) .extra,
    ((bodyX a s).slot 0x10, (bodyX a s).slot 0x18), ?_, buck, bodyX_scratch a s,
    bodyX_pc a s, rfl, ?_⟩
  · exact Trail.hit .extra r b e pos ok step
  · exact ⟨bodyX_slot10 a s, bodyX_slot18 a s⟩
private theorem hitTail {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8} {r : Chunk} {e : W × W}
    (hs : Buckets a b i p q s) (pos : s.pc = 0xc10) (ed : Edge s e)
    (ok : fits (operands s .tail) r b e = true) :
    ∃ t v, Trail a 1 s t [tok r b e v none] ∧
      Buckets a b i p q t ∧ t.scratch = s.scratch ∧ t.pc = 0xc76 ∧ result t .tail = v := by
  have tick := tickT a s
  have okT : (bodyT a s).ok = true := bodyT_ok hs.toFrame ed
  have step : advance a s = some (bodyT a s) := advance_ok hs.toFrame pos tick okT
  have buck := bucketsCarry hs okT ((bodyT_live a s).trans hs.toFrame.live) (bodyT_scratch a s)
    (bodyT_sp a s) (bodyT_bp a s) (bodyT_r10 a s) (bodyT_r11 a s)
    (fun d _ => bodyT_stack a s d)
  refine ⟨bodyT a s, result (bodyT a s) .tail, ?_, buck, bodyT_scratch a s, bodyT_pc a s, rfl⟩
  exact Trail.hit .tail r b e pos ok step

private theorem lastWord (laws : MemoryRules) {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8}
    {e : W × W} {rs vs : List Chunk} (hv : a.valid = true) (hm : 129 ≤ a.m)
    (hs : Buckets a b i p q s) (ed : Edge s e) (pos : s.pc = 0xbe1)
    (h : Progress a rs p q s.scratch (a.blocks-1) vs) :
    Suffix a i b e rs vs (a.blocks-1) 3 s := by
  have min := (geom a hm).2.2.2.1
  have lt : a.blocks-1 < a.blocks := by omega
  obtain ⟨r,idx,feed,_⟩ := Progress.feed laws h hv hm b lt
  obtain ⟨u,gap,hu,mu,pu,eu,ok⟩ := loadTail hs ed pos feed
  obtain ⟨z,v,run,hz,mz,pz,val⟩ := hitTail hu pu eu ok
  obtain ⟨t,endPath,ht,pt,mt⟩ := storeTail laws hv hz pz val (h.bound hm lt)
  have done := Progress.push laws h hm lt idx v
  have len := h.shape.1
  rw [← mu,← mz,← mt,show a.blocks-1+1 = a.blocks by omega] at done
  refine ⟨t,[⟨r.x,v⟩],_,(gap.cat run).cat endPath,?_,done.close ht pt⟩
  rw [uncons idx,List.drop_eq_nil_of_le (by omega)]
  exact .last

private theorem penultimate (laws : MemoryRules) {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8}
    {e : W × W} {rs vs : List Chunk} (hv : a.valid = true) (hm : 129 ≤ a.m)
    (hs : Buckets a b i p q s) (ed : Edge s e) (pos : s.pc = 0xb15)
    (h : Progress a rs p q s.scratch (a.blocks-2) vs) :
    Suffix a i b e rs vs (a.blocks-2) 6 s := by
  have min := (geom a hm).2.2.2.1
  have lt : a.blocks-2 < a.blocks := by omega
  obtain ⟨r,idx,feed,full⟩ := Progress.feed laws h hv hm b lt
  obtain ⟨u,gap,hu,mu,pu,eu,ok⟩ := loadExtra hs ed pos feed
  obtain ⟨z,v,e',run,hz,mz,pz,val,ez⟩ := hitExtra hu pu eu ok
  obtain ⟨t,g,ht,pt,mt,et⟩ := storeExtra laws hv hz pz ez val (h.bound hm lt)
  have next := Progress.push laws h hm lt idx v
  have len := h.shape.1
  have k : a.blocks-2+1 = a.blocks-1 := by omega
  rw [← mu,← mz,← mt,k] at next
  have fin := lastWord laws hv hm ht et pt next
  rw [← k] at fin
  exact fin.push ((gap.cat run).cat g) idx (full (by omega)) (by omega) (by decide)

private theorem afterPairs (laws : MemoryRules) {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8}
    {e : W × W} {rs vs : List Chunk} (hv : a.valid = true) (hm : 129 ≤ a.m)
    (hs : Buckets a b i p q s) (ed : Edge s e) (pos : s.pc = 0xb05)
    (h : Progress a rs p q s.scratch (2*((a.blocks-2)/2)+1) vs) :
    Suffix a i b e rs vs (2*((a.blocks-2)/2)+1) 7 s := by
  have min := (geom a hm).2.2.2.1
  obtain ⟨t,g,ht,mt,et,pt⟩ := singleTest hs pos ed
  rw [← mt] at h
  by_cases even : (a.blocks-2)%2 = 0
  · rw [ite_eq_left even] at pt
    rw [show 2*((a.blocks-2)/2)+1 = a.blocks-1 by omega] at h ⊢
    exact (lastWord laws hv hm ht et pt h).quiet g (by decide)
  · rw [ite_eq_right even] at pt
    rw [show 2*((a.blocks-2)/2)+1 = a.blocks-2 by omega] at h ⊢
    exact (penultimate laws hv hm ht et pt h).quiet g (by decide)

-- The middle loop executes two full words. The store for the first
-- is in the *same* fragment as the second load. Read the next word
-- via the profile and old-row facts in the post-store memory.
private theorem pairs (laws : MemoryRules) {a : Call} {s : Cpu} {i p q : Nat} {b : UInt8}
    {e : W × W} {rs vs : List Chunk} (hv : a.valid = true) (hm : 129 ≤ a.m)
    (hs : Buckets a b i p q s) (ed : Edge s e) {j : Nat} (pos : s.pc = 0x961)
    (cnt : Has s 0x40 (w j)) (h : Progress a rs p q s.scratch (2*j+1) vs)
    (left : Nat) (remaining : j + left = (a.blocks-2)/2) :
    Suffix a i b e rs vs (2*j+1) (6*left + 8) s := by
  have min := (geom a hm).2.2.2.1
  induction left generalizing j s e vs with
  | zero =>
    simp only [Nat.add_zero] at remaining
    subst j
    obtain ⟨t,g,ht,mt,et,_,pt⟩ := pairTest laws hv hs pos ed cnt (Nat.le_refl _)
    rw [ite_eq_left rfl] at pt
    rw [← mt] at h
    exact (afterPairs laws hv hm ht et pt h).quiet g (by decide)
  | succ n ih =>
    have len := h.shape.1
    have l : 2*j+1 < a.blocks := by omega
    have l' : 2*j+2 < a.blocks := by omega
    obtain ⟨u,g,hu,mu,eu,cu,pu⟩ := pairTest laws hv hs pos ed cnt (by omega)
    rw [ite_eq_right (by omega)] at pu
    rw [← mu] at h
    obtain ⟨r,idx,feed,full⟩ := Progress.feed laws h hv hm b l
    obtain ⟨z,load,hz,mz,pz,iz,rz,ez,ok⟩ := loadEven hu eu cu pu feed
    obtain ⟨v0,val0,alt,run,h0,m0,p0,res0,i0,r0,e0⟩ := hitEven hz pz iz rz ez ok
    have bound := h.bound hm l
    have next := Progress.push laws h hm l idx val0
    rw [← mz,← m0] at next
    obtain ⟨r',idx',feed',full'⟩ := Progress.feed laws next hv hm b l'
    obtain ⟨y,load',hy,my,py,iy,ey,ok'⟩ := loadOdd laws hv h0 p0 i0 r0 e0 res0 bound feed'
    obtain ⟨v1,val1,edge,run',h1,m1,p1,res1,i1,e1⟩ := hitOdd hy py iy ey ok'
    obtain ⟨t,store,ht,pt,mt,et,ct⟩ := storePair laws hv h1 p1 i1 e1 res1 (next.bound hm l')
    have done := Progress.push laws next hm l' idx' val1
    rw [← my,← m1,← mt,show 2*j+2+1 = 2*(j+1)+1 by omega] at done
    have rest := ih ht et pt ct done (by omega)
    rw [show 2*(j+1)+1 = 2*j+2+1 by omega] at rest
    have odd := rest.push ((load'.cat run').cat store) idx' (full' (by omega))
      (by omega) (n := 6*n+11) (by omega)
    exact odd.push ((g.cat load).cat run) idx (full (by omega)) (by omega) (by omega)

private theorem line (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {b : UInt8}
    {rs : List Chunk} (hv : a.valid = true) (hm : 129 ≤ a.m) (hs : Outer a s i rs)
    (hy : a.y[i]? = some b) : ∃ t vs ts, Trail a (64*(a.blocks+1)) s t ts ∧
      Line b (bits zero) rs vs ts ∧ Outer a t (i+1) vs := by
  have min := (geom a hm).2.2.2.1
  have len := hs.shape.1
  have lt : 0 < a.blocks := by omega
  obtain ⟨u,p,q,g,hu,pu,h⟩ := beginRow laws hv hs hy
  obtain ⟨r,idx,feed,full⟩ := Progress.feed laws h hv hm b lt
  obtain ⟨z,load,hz,mz,pz,ok⟩ := loadHead laws hv hu hy pu feed
  obtain ⟨y,v,e,run,hy',my,py,val,ey⟩ := hitHead hz pz ok
  obtain ⟨t,store,ht,pt,mt,et,ct⟩ := storeHead laws hv hy' py ey val (h.bound hm lt)
  have next := Progress.push laws h hm lt idx v
  rw [← mz,← my,← mt] at next
  have rest := pairs laws hv hm ht et (j := 0) pt ct next ((a.blocks-2)/2) (by omega)
  have all := rest.push (((g.cat load).cat run).cat store) idx (full (by omega))
    (by omega) (n := 64*(a.blocks+1)) (by omega)
  simpa only [Suffix,Nat.mul_zero,List.drop_zero,List.nil_append] using all

end Wide

theorem longLine (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {b : UInt8}
    {rs : List Chunk} (hv : a.valid = true) (hm : 129 ≤ a.m) (hs : Outer a s i rs)
    (hy : a.y[i]? = some b) : ∃ t vs ts, Trail a (64*(a.blocks+1)) s t ts ∧
      Line b (bits zero) rs vs ts ∧ Outer a t (i+1) vs :=
  Wide.line laws hv hm hs hy

end NobleByteLev.Blocks.Native
