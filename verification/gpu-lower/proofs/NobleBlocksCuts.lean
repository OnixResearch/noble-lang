import NobleBlocksExecution

/-! Cut points for the 3,660-byte Blocks kernel. All indices below are byte
offsets, except for explicit column and chunk indices. The bounds count
machine fragments, not x86 instructions or processor cycles. -/
set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)

abbrev Buf := Array (Option UInt8)
abbrev w (n : Nat) : W := BitVec.ofNat 64 n
def Call.blocks (a : Call) := (a.m - 1) / 64 + 1
def Call.pitch (a : Call) := if a.m ≤ 30 then (a.m + 7) / 8 else 8 * a.blocks
def Call.base (a : Call) := a.ctx + 16
def Call.xptr (a : Call) := a.io + w a.xo
def Call.yptr (a : Call) := a.io + w a.yo
def Call.column (a : Call) (j : Nat) := (a.x.drop (64*j)).take 64

def byteW (b : UInt8) : W := b.toBitVec.setWidth 64
def lowBucket (b : UInt8) := b.toNat % 16
def highBucket (b : UInt8) := b.toNat / 16

def Has (s : Cpu) (off : Nat) (v : W) : Prop := s.stack (48+off) = some v

theorem Has.val {s : Cpu} {off : Nat} {v : W} (h : Has s off v) : s.slot off = v := by
  simp [Cpu.slot, show s.stack (48+off) = some v from h]

structure Frame (a : Call) (s : Cpu) : Prop where
  ok : s.ok = true
  live : s.returned = none
  sp : s.r .rsp = a.sp - 272
  bp : s.r .rbp = a.sp - 48
  bx : s.stack 8 = some (a.regs .rbx)
  r12 : s.stack 16 = some (a.regs .r12)
  r13 : s.stack 24 = some (a.regs .r13)
  r14 : s.stack 32 = some (a.regs .r14)
  r15 : s.stack 40 = some (a.regs .r15)
  rbp : s.stack 48 = some (a.regs .rbp)
  size : s.scratch.size = a.space
  m : Has s 0x98 (w a.m)
  n : Has s 0xb8 (w a.n)
  prev : Has s 0xd8 (w (a.m-1))
  whole : Has s 0xa8 (w (a.blocks-1))
  count : Has s 0xd0 (w a.blocks)
  base : Has s 0x50 a.base
  yptr : Has s 0x68 a.yptr

structure Start (a : Call) (s : Cpu) : Prop extends Frame a s where
  dst : Has s 0x78 a.base
  xptr : s.r .rbx = a.xptr
  pc : s.pc = if a.m ≤ 3 then 0xf2 else 0x20a

structure Tables (a : Call) (s : Cpu) : Prop extends Frame a s where
  dst : Has s 0x78 a.base
  pitch : Has s 0x48 (w a.pitch)
  bytes : Has s 0x38 (w (32*a.pitch))
  high : Has s 0x58 (a.base + w (16*a.pitch))

def Span (a : Call) (buf : Buf) (i : Nat) (v : Planes) : Prop :=
  i + 16 ≤ a.space ∧ loadBytes buf i 8 = some v.lo ∧ loadBytes buf (i+8) 8 = some v.hi

def Stored (a : Call) (buf : Buf) (off : Nat) (rs : List Chunk) : Prop :=
  ∀ j r, rs[j]? = some r → Span a buf (off+16*j) r.v

def Shape (a : Call) (rs : List Chunk) : Prop :=
  rs.length = a.blocks ∧ ∀ j r, rs[j]? = some r → r.x = a.column j

structure FinalRow (a : Call) (t : Cpu) (rs : List Chunk) : Prop where
  frame : Frame a t
  pc : t.pc = 0xcaa
  shape : Shape a rs
  stored : ∃ off, Has t 0x78 (a.base + w off) ∧ Stored a t.scratch off rs

-- Lookup property for both compact (overlapping) and full-width loads.
def Lookup (a : Call) (buf : Buf) : Prop := ∀ (b : UInt8) (j : Nat), j < a.blocks →
  ∃ lo hi : W,
    loadBytes buf (lowBucket b * a.pitch + 8*j) 8 = some lo ∧
    loadBytes buf (16*a.pitch + highBucket b * a.pitch + 8*j) 8 = some hi ∧
    ((lo &&& hi) &&& keep (a.column j).length) =
      (eqMask (a.column j) b &&& keep (a.column j).length)

-- Each token represents one actual visit; no digit or edit algorithm is run.
structure Token where
  r : Chunk
  b : UInt8
  e : W × W
  v : Planes
  out : Option (W × W)

inductive Trail (a : Call) : Nat → Cpu → Cpu → List Token → Prop where
  | nil (s) : Trail a 0 s s []
  | quiet {s t} : event s.pc = false → advance a s = some t → Trail a 1 s t []
  | hit {s t} (p : Site) (r : Chunk) (b : UInt8) (e : W × W) :
      s.pc = p.pc → fits (operands s p) r b e = true → advance a s = some t →
      Trail a 1 s t [⟨r,b,e,result t p,outgoing t p⟩]
  | cat {k l s t u xs ys} : Trail a k s t xs → Trail a l t u ys → Trail a (k+l) s u (xs ++ ys)
  | mono {k l s t xs} : Trail a k s t xs → k ≤ l → Trail a l s t xs

abbrev Gap (a : Call) (k : Nat) (s t : Cpu) := Trail a k s t []

inductive Line (b : UInt8) : W × W → List Chunk → List Chunk → List Token → Prop where
  | last {r : Chunk} {v e out} : Line b e [r] [⟨r.x,v⟩] [⟨r,b,e,v,out⟩]
  | more {r : Chunk} {v e q rs vs ts} : r.x.length = 64 → rs ≠ [] → Line b q rs vs ts →
      Line b e (r :: rs) (⟨r.x,v⟩ :: vs) (⟨r,b,e,v,some q⟩ :: ts)

inductive Batch : Bytes → List Chunk → List Chunk → List Token → Prop where
  | nil (rs) : Batch [] rs rs []
  | cons {b bs rs us vs xs ys} : Line b (bits zero) rs us xs → Batch bs us vs ys →
      Batch (b::bs) rs vs (xs ++ ys)

-- A common loose bound leaves room for prologue, profiling and seed loops.
def rowBound (a : Call) := 128 * (a.n+1) * (a.blocks+1)

def Produced (a : Call) (s : Cpu) : Prop := ∃ t rs ts,
  Trail a (rowBound a) s t ts ∧ Batch a.y (seed a.x) rs ts ∧ FinalRow a t rs

-- Machine laws used across the symbolic executions, proved once for all
-- calls. These are proof parameters, instantiated by memoryRules below all
-- cut points in the closed theorem.
structure MemoryRules : Prop where
  extent {a : Call} : a.valid = true → a.x.length = a.m ∧ a.y.length = a.n ∧
      a.m ≤ a.n ∧ a.n ≤ 1073741823
  readX {a : Call} (hv : a.valid = true) (s : Cpu) {i : Nat} {b : UInt8} :
      a.x[i]? = some b → loadHeap a s (a.xptr + w i) true = some (byteW b)
  readY {a : Call} (hv : a.valid = true) (s : Cpu) {i : Nat} {b : UInt8} :
      a.y[i]? = some b → loadHeap a s (a.yptr + w i) true = some (byteW b)
  read {a : Call} (hv : a.valid = true) (s : Cpu) {i : Nat} (h : i < a.space) (byte : Bool) :
      loadHeap a s (a.base + w i) byte = loadBytes s.scratch i (if byte then 1 else 8)
  store {a : Call} (hv : a.valid = true) (s : Cpu) (sz : s.scratch.size = a.space)
      (i : Nat) (v : W) (byte : Bool) (h : i + (if byte then 1 else 8) ≤ a.space) :
      storeHeap a s (a.base + w i) v byte =
        {s with scratch := writeBytes i v (if byte then 1 else 8) s.scratch}
  size (i : Nat) (v : W) (n : Nat) (buf : Buf) : (writeBytes i v n buf).size = buf.size
  roundtrip {i : Nat} (v : W) {buf : Buf} : i+8 ≤ buf.size →
      loadBytes (writeBytes i v 8 buf) i 8 = some v
  preserve (i : Nat) (v : W) (n : Nat) (buf : Buf) (j m : Nat) :
      i+n ≤ j ∨ j+m ≤ i → loadBytes (writeBytes i v n buf) j m = loadBytes buf j m

def Call.padding (a : Call) := if a.m ≤ 30 then 8 else 0
def Call.unitSize (a : Call) := if a.m ≤ 30 then 1 else 8
def Call.pos (a : Call) (i : Nat) := if a.m ≤ 30 then i/8 else 8*(i/64)
def Call.mark (a : Call) (i : Nat) : W := (1 : W) <<< (if a.m ≤ 30 then i%8 else i%64)
def Call.lowPos (a : Call) (b : UInt8) (i : Nat) := lowBucket b * a.pitch + a.pos i
def Call.highPos (a : Call) (b : UInt8) (i : Nat) := 16*a.pitch + highBucket b * a.pitch + a.pos i

def Cleared (buf : Buf) (n : Nat) : Prop := ∀ j, j < n → loadBytes buf (8*j) 8 = some 0

-- Interface between the profile proof and the concrete x86 loop.
structure ProfileRules (a : Call) (seen : Nat → Buf → Prop) : Prop where
  limit : 32*a.pitch + a.padding ≤ a.space
  start (buf : Buf) : buf.size = a.space → Cleared buf (4*a.pitch + a.padding/8) → seen 0 buf
  update {i : Nat} {buf : Buf} {b : UInt8} : seen i buf → a.x[i]? = some b →
    let l := a.lowPos b i
    let h := a.highPos b i
    let n := a.unitSize
    l+n ≤ a.space ∧ h+n ≤ a.space ∧ ∃ x y,
      loadBytes buf l n = some x ∧ loadBytes buf h n = some y ∧
      seen (i+1) (writeBytes h (y ||| a.mark i) n (writeBytes l (x ||| a.mark i) n buf))
  done (buf : Buf) : seen a.m buf → Lookup a buf

def Call.tableEnd (a : Call) := 32*a.pitch
def Call.stride (a : Call) := 16*a.blocks

def PairOffsets (a : Call) (p q : Nat) :=
  (p = a.tableEnd ∧ q = a.tableEnd+a.stride) ∨ (p = a.tableEnd+a.stride ∧ q = a.tableEnd)

-- The seed at 79d reads the table length from 38. Once the row loop
-- starts, 9a9 reuses that slot to pass an edge to the next word.
structure RowFrame (a : Call) (s : Cpu) : Prop extends Frame a s where
  dst : Has s 0x78 a.base
  pitch : Has s 0x48 (w a.pitch)
  high : Has s 0x58 (a.base + w (16*a.pitch))

theorem Tables.rowFrame {a : Call} {s : Cpu} (hs : Tables a s) : RowFrame a s :=
  ⟨hs.toFrame, hs.dst, hs.pitch, hs.high⟩

structure Outer (a : Call) (s : Cpu) (i : Nat) (rs : List Chunk) : Prop extends RowFrame a s where
  pc : s.pc = 0x870
  lookup : Lookup a s.scratch
  iter : Has s 0xa0 (w i)
  pairs : Has s 0xc8 (w ((a.blocks-2)/2))
  single : Has s 0xc0 (w ((a.blocks-2)%2))
  lastM : Has s 0x70 (w (8*(a.blocks-1)))
  lastP : Has s 0x60 (w (16*(a.blocks-1)))
  penM : Has s 0x90 (w (8*(a.blocks-2)))
  penP : Has s 0x88 (w (16*(a.blocks-2)))
  penH : Has s 0x80 (w (16*(a.blocks-2)+8))
  shape : Shape a rs
  rows : ∃ p q, PairOffsets a p q ∧ s.r .r10 = a.base + w p ∧ s.r .r11 = a.base + w q ∧
      Stored a s.scratch p rs

-- The postcondition of the epilogue used by both entry paths.
structure ExitReady (a : Call) (s : Cpu) : Prop where
  ok : s.ok = true
  live : s.returned = none
  sp : s.r .rsp = a.sp - 272
  bp : s.r .rbp = a.sp - 48
  bx : s.stack 8 = some (a.regs .rbx)
  r12 : s.stack 16 = some (a.regs .r12)
  r13 : s.stack 24 = some (a.regs .r13)
  r14 : s.stack 32 = some (a.regs .r14)
  r15 : s.stack 40 = some (a.regs .r15)
  rbp : s.stack 48 = some (a.regs .rbp)
  pc : s.pc = 0xe33
  score : (s.stack (48+0xb0)).isSome = true

def ExitLaw (a : Call) := ∀ s, ExitReady a s → ∃ t, advance a s = some t ∧ restored a t = true

-- The long schedule uses 32 buckets followed by two disjoint rows.
-- Each bucket holds one qword per chunk, each row two qwords per chunk.
theorem geom (a : Call) (hm : 129 ≤ a.m) :
    a.pitch = 8 * a.blocks ∧ a.tableEnd = 32 * a.pitch ∧ a.stride = 16 * a.blocks ∧
    3 ≤ a.blocks ∧ a.tableEnd + 2 * a.stride ≤ a.space ∧
    ∀ j, j < a.blocks → 8 * j + 8 ≤ a.pitch := by
  have hp : a.pitch = 8 * a.blocks := ite_eq_right (by omega : ¬a.m ≤ 30)
  refine ⟨hp,rfl,rfl,?_,?_,?_⟩
  · unfold Call.blocks; omega
  · rw [Call.tableEnd, Call.stride, hp, Call.space, Call.blocks]; omega
  · intro j hj; omega

theorem column_len (laws : MemoryRules) (a : Call) (hv : a.valid = true) (hm : 0 < a.m)
    {j : Nat} (_hj : j < a.blocks) :
    (a.column j).length ≤ 64 ∧ (j + 1 < a.blocks → (a.column j).length = 64) ∧
    0 < (a.column (a.blocks - 1)).length := by
  simp only [Call.column, List.length_take, List.length_drop, (laws.extent hv).1, Call.blocks] at *
  omega

theorem lookup_write (laws : MemoryRules) (a : Call) (buf : Buf) (h : Lookup a buf)
    {i : Nat} {v : W} (hm : 30 < a.m) (hi : 32 * a.pitch ≤ i) :
    Lookup a (writeBytes i v 8 buf) := by
  intro b j hj
  have hp : a.pitch = 8 * a.blocks := ite_eq_right (by omega : ¬a.m ≤ 30)
  have bl : lowBucket b ≤ 15 := by unfold lowBucket; omega
  have bh : highBucket b ≤ 15 := by
    unfold highBucket
    have hb : b.toNat < 256 := b.toBitVec.isLt
    omega
  have l := Nat.mul_le_mul_right a.pitch bl
  have r := Nat.mul_le_mul_right a.pitch bh
  rw [laws.preserve _ _ _ _ _ _ (Or.inr (by omega)),
      laws.preserve _ _ _ _ _ _ (Or.inr (by omega))]
  exact h b j hj

theorem stored_write (laws : MemoryRules) (a : Call) (buf : Buf) {p : Nat} {rs : List Chunk}
    (h : Stored a buf p rs) (len : rs.length ≤ a.blocks) {i : Nat} {v : W}
    (hdis : i + 8 ≤ p ∨ p + 16 * a.blocks ≤ i) : Stored a (writeBytes i v 8 buf) p rs := by
  intro j r hj
  have lt : j < rs.length := by
    by_cases m : j < rs.length
    · exact m
    rw [List.getElem?_eq_none (by omega)] at hj
    cases hj
  unfold Span
  rw [laws.preserve _ _ _ _ _ _ (by omega), laws.preserve _ _ _ _ _ _ (by omega)]
  exact h j r hj

theorem span_write (laws : MemoryRules) (a : Call) (buf : Buf) {i : Nat} {v : Planes}
    (hin : i + 16 ≤ a.space) (hsize : buf.size = a.space) :
    Span a (writeBytes (i+8) v.hi 8 (writeBytes i v.lo 8 buf)) i v := by
  refine ⟨hin,?_,laws.roundtrip _ ?_⟩
  · rw [laws.preserve _ _ _ _ _ _ (Or.inr (Nat.le_refl _))]
    exact laws.roundtrip _ (by omega)
  · rw [laws.size]; omega

-- Each store reloads its base; a symbolic heap write is kept intact until
-- the memory law has been applied to that individual instruction.
private def savePlane (a : Call) (s : Cpu) (reg : Gpr) (offset : W) : Cpu :=
  let u := step a s (.load false .rdx ⟨.rbp,none,-0x50⟩)
  step a u (.store false ⟨.rdx,none,offset⟩ reg)

private def jumpOne (a : Call) (s : Cpu) (pc : Nat) (off : BitVec 32) :=
  let u := step a s (.reg (.jmpRel32 off))
  if u.pc ≤ pc then compact u else u

private def commitOne (a : Call) (s : Cpu) (lo hi : Gpr) :=
  savePlane a (savePlane a s lo (w 0)) hi (w 8)

set_option maxRecDepth 10000 in
private theorem tiny_commit (a : Call) (s : Cpu) :
    tick a 0x1f6 s = jumpOne a (commitOne a {s with pc := 0x20a} .r12 .r8) 0x1f6 0xaa0 := by rfl

set_option maxRecDepth 10000 in
private theorem short_commit (a : Call) (s : Cpu) :
    tick a 0x5db s = jumpOne a (commitOne a {s with pc := 0x5ef} .r14 .r9) 0x5db 0x6bb := by rfl

private def putPlane (a : Call) (s : Cpu) (i : Nat) (v : W) :=
  {s with r := updateReg s.r .rdx a.base, scratch := writeBytes i v 8 s.scratch}

private theorem plane_ok (laws : MemoryRules) {a : Call} {s : Cpu} {v : W}
    (hv : a.valid = true) (hs : Frame a s) (reg : Gpr) (h : updateReg s.r .rdx a.base reg = v)
    (i : Nat) (hi : i + 8 ≤ a.space) :
    savePlane a s reg (w i) = putPlane a s i v := by
  let x := {s with r := updateReg s.r .rdx a.base}
  have load : step a s (.load false .rdx ⟨.rbp,none,-0x50⟩) = x := by
    change {s with r := updateReg s.r .rdx (s.slot 0x50), ok := s.ok && (inFrame a s 0x50 &&
      (s.stack (48+0x50)).isSome)} = x
    have good : inFrame a s 0x50 = true := by
      simp only [inFrame,hs.sp,hs.bp,beq_self_eq_true]; rfl
    rw [hs.base.val, good, show s.stack (48+0x50) = _ from hs.base]
    simp [x]
  rw [savePlane, load]
  change storeHeap a x (if w i == 0 then a.base else a.base + w i) (updateReg s.r .rdx a.base reg) false = _
  rw [h]
  have addr : (if w i == 0 then a.base else a.base + w i) = a.base + w i := by
    split
    · rename_i eq; rw [beq_iff_eq.mp eq]; exact (BitVec.add_zero _).symm
    · rfl
  rw [addr]
  exact laws.store hv x hs.size i v false hi

set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private def writtenOne (a : Call) (s : Cpu) (v : Planes) :=
  putPlane a (putPlane a s 0 v.lo) 8 v.hi

private theorem committed (laws : MemoryRules) {a : Call} {s : Cpu} {v : Planes}
    (hv : a.valid = true) (hm : 0 < a.m) (hs : Frame a s)
    (lo hi : Gpr) (hl : updateReg s.r .rdx a.base lo = v.lo)
    (hh : updateReg (updateReg s.r .rdx a.base) .rdx a.base hi = v.hi) :
    commitOne a s lo hi = writtenOne a s v := by
  have big : 16 ≤ a.space := by unfold Call.space; omega
  let x := putPlane a s 0 v.lo
  have sz : x.scratch.size = a.space := by
    simp only [x,putPlane,laws.size,hs.size]
  have hx : Frame a x := {hs with size := sz}
  have low := plane_ok laws hv hs lo hl 0 (by omega)
  have high := plane_ok laws hv hx hi hh 8 big
  exact (congrArg (fun st => savePlane a st hi (w 8)) low).trans high

theorem finish_one (laws : MemoryRules) {a : Call} {s : Cpu} {r : Chunk}
    (hv : a.valid = true) (hm : 0 < a.m) (hs : Frame a s) (dst : Has s 0x78 a.base)
    (shape : Shape a [r])
    (site : (s.pc = 0x1f6 ∧ s.r .r12 = r.v.lo ∧ s.r .r8 = r.v.hi) ∨
            (s.pc = 0x5db ∧ s.r .r14 = r.v.lo ∧ s.r .r9 = r.v.hi)) :
    ∃ t, Gap a 1 s t ∧ FinalRow a t [r] := by
  let t := {writtenOne a s r.v with pc := 0xcaa}
  have big : 16 ≤ a.space := by unfold Call.space; omega
  have siz : t.scratch.size = a.space := by
    simp only [t,writtenOne,putPlane,laws.size,hs.size]
  have ht : Frame a t := {hs with size := siz}
  have done : tick a s.pc s = t ∧ event s.pc = false := by
    rcases site with ⟨pc,lo,hi⟩|⟨pc,lo,hi⟩
    · rw [pc,tiny_commit, committed laws hv hm (s := {s with pc := 0x20a})
        (v := r.v) {hs with} .r12 .r8 lo hi]
      exact ⟨rfl,rfl⟩
    · rw [pc,short_commit, committed laws hv hm (s := {s with pc := 0x5ef})
        (v := r.v) {hs with} .r14 .r9 lo hi]
      exact ⟨rfl,rfl⟩
  refine ⟨t,.quiet done.2 ?_,ht,rfl,shape,0,?_,?_⟩
  · simp [advance,done.1,hs.ok,hs.live,ht.ok]
  · rw [show a.base + w 0 = a.base from BitVec.add_zero _]; exact dst
  · intro j u idx
    cases j with
    | zero =>
      have eq : r = u := Option.some.inj idx
      subst u
      have H := span_write laws a s.scratch (i := 0) (v := r.v) big hs.size
      simp only [t, writtenOne, putPlane, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at H ⊢
      exact H
    | succ j => simp at idx

-- The two-word schedule spills the low plane of the second word at 08.
private def saveSpill (a : Call) (s : Cpu) :=
  let x := step a s (.load false .rdx ⟨.rbp,none,-0x50⟩)
  let y := step a x (.load false .rax ⟨.rbp,none,-8⟩)
  step a y (.store false ⟨.rdx,none,w 16⟩ .rax)

private def spillResult (a : Call) (s : Cpu) (v : W) :=
  {s with
    r := updateReg (updateReg s.r .rdx a.base) .rax v
    scratch := writeBytes 16 v 8 s.scratch}

private theorem double_commit (a : Call) (s : Cpu) :
    tick a 0x775 s = jumpOne a (savePlane a (saveSpill a
      (commitOne a {s with pc := 0x79d} .r15 .r8)) .r9 (w 24)) 0x775 (0xcaa-0x79d) := by rfl

private theorem spill_ok (laws : MemoryRules) {a : Call} {s : Cpu} {v : W}
    (hv : a.valid = true) (hs : Frame a s) (h : Has s 8 v) (hi : 24 ≤ a.space) :
    saveSpill a s = spillResult a s v := by
  let x := {s with r := updateReg (updateReg s.r .rdx a.base) .rax v}
  have loads : step a (step a s (.load false .rdx ⟨.rbp,none,-0x50⟩))
      (.load false .rax ⟨.rbp,none,-8⟩) = x := by
    change {s with
      r := updateReg (updateReg s.r .rdx (s.slot 0x50)) .rax (s.slot 8)
      ok := s.ok && (inFrame a s 0x50 && (s.stack (48+0x50)).isSome) &&
        (inFrame a s 8 && (s.stack (48+8)).isSome)} = x
    have g : inFrame a s 0x50 = true ∧ inFrame a s 8 = true := by
      simp only [inFrame,hs.sp,hs.bp,beq_self_eq_true]; exact ⟨rfl,rfl⟩
    rw [hs.base.val,h.val,g.1,g.2,show s.stack (48+0x50) = _ from hs.base,
      show s.stack (48+8) = _ from h]
    simp [x]
  simp only [saveSpill,loads]
  exact laws.store hv x hs.size 16 v false hi

private theorem later_store (laws : MemoryRules) {a : Call} {buf : Buf} {v : Planes} {i j : Nat}
    (h : Span a buf i v) (u : W) (hj : i+16 ≤ j) : Span a (writeBytes j u 8 buf) i v := by
  unfold Span
  rw [laws.preserve _ _ _ _ _ _ (Or.inr (by omega)),laws.preserve _ _ _ _ _ _ (Or.inr (by omega))]
  exact h

private theorem savedPair (laws : MemoryRules) (a : Call) (buf : Buf) (x y : Planes)
    (big : 32 ≤ a.space) (size : buf.size = a.space) :
    let z := writeBytes 8 x.hi 8 (writeBytes 0 x.lo 8 buf)
    let t := writeBytes 24 y.hi 8 (writeBytes 16 y.lo 8 z)
    Span a t 0 x ∧ Span a t 16 y := by
  let z := writeBytes 8 x.hi 8 (writeBytes 0 x.lo 8 buf)
  have h0 : Span a z 0 x := by
    have h := span_write laws a buf (i := 0) (v := x) (by omega) size
    simp only [Nat.zero_add] at h
    exact h
  have size' : z.size = a.space := by simp only [z,laws.size,size]
  refine ⟨?_,?_⟩
  · exact later_store laws (j := 24) (later_store laws (j := 16) h0 y.lo (by decide)) y.hi (by decide)
  · have h := span_write laws a z (i := 16) (v := y) big size'
    rw [show 16+8 = 24 by rfl] at h
    exact h

theorem double_finish (laws : MemoryRules) {a : Call} {s : Cpu} {r0 r1 : Chunk}
    (hv : a.valid = true) (hs : Frame a s) (dst : Has s 0x78 a.base)
    (pc : s.pc = 0x775) (shape : Shape a [r0, r1])
    (lo0 : s.r .r15 = r0.v.lo) (hi0 : s.r .r8 = r0.v.hi)
    (lo1 : Has s 8 r1.v.lo) (hi1 : s.r .r9 = r1.v.hi) :
    ∃ t, Gap a 1 s t ∧ FinalRow a t [r0, r1] := by
  have len : 2 = (a.m - 1) / 64 + 1 := shape.1
  have big : 32 ≤ a.space := by unfold Call.space; omega
  let x := writtenOne a {s with pc := 0x79d} r0.v
  let y := spillResult a x r1.v.lo
  let z := putPlane a y 24 r1.v.hi
  let t := {z with pc := 0xcaa}
  have sx : x.scratch.size = a.space := by simp only [x,writtenOne,putPlane,laws.size,hs.size]
  have sy : y.scratch.size = a.space := by simp only [y,spillResult,laws.size,sx]
  have st : t.scratch.size = a.space := by simp only [t,z,putPlane,laws.size,sy]
  have hx : Frame a x := {hs with size := sx}
  have hy : Frame a y := {hs with size := sy}
  have ht : Frame a t := {hs with size := st}
  have low : commitOne a {s with pc := 0x79d} .r15 .r8 = x :=
    committed laws hv (by omega) (s := {s with pc := 0x79d}) (v := r0.v) {hs with} .r15 .r8 lo0 hi0
  have middle : saveSpill a x = y := spill_ok laws hv hx lo1 (by omega)
  have high : savePlane a y .r9 (w 24) = z := plane_ok laws hv hy .r9 hi1 24 big
  have go : tick a s.pc s = t := by
    rw [pc, double_commit, low, middle, high]
    rfl
  refine ⟨t,.quiet (by rw [pc]; rfl) ?_,ht,rfl,shape,0,?_,?_⟩
  · simp [advance,go,hs.ok,hs.live,ht.ok]
  · rw [show a.base + w 0 = a.base from BitVec.add_zero _]; exact dst
  · have pair := savedPair laws a s.scratch r0.v r1.v big hs.size
    intro j r id
    match j with
    | 0 =>
      have E : r0 = r := Option.some.inj id
      subst r
      simp only [t,z,y,x,writtenOne,putPlane,spillResult,Nat.mul_zero,Nat.add_zero]
      exact pair.1
    | 1 =>
      have E : r1 = r := Option.some.inj id
      subst r
      simp only [t,z,y,x,writtenOne,putPlane,spillResult,Nat.mul_one,Nat.zero_add]
      exact pair.2
    | _+2 => simp at id

-- Before clearing the profiles, select the pitch and compute the high half.
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

private def smallFlag (s : Cpu) : W :=
  let yes := evalCond .ule (flagsOfSub (s.slot 0x98) 30)
  (((s.r .rax &&& 0xffffffffffffff00) ||| w yes.toNat) &&& 255)

private def setup20 (a : Call) (s : Cpu) (p : Nat) : Cpu :=
  let pitch := s.slot 0xd0 <<< 3
  let yes := evalCond .ule (flagsOfSub (s.slot 0x98) 30)
  let x := (s.r .rax &&& 0xffffffffffffff00) ||| w yes.toNat
  {s with
    pc := p
    r := updateReg (updateReg (updateReg (updateReg s.r .r8 (s.slot 0xd0)) .r8 pitch)
      .rax x) .r10 (smallFlag s)
    stack := fun i => if i == 48+0x48 then some pitch else s.stack i
    flags := some (flagsOfTest (smallFlag s))
    ok := s.ok && (inFrame a s 0xd0 && (s.stack (48+0xd0)).isSome) && inFrame a s 0x48 &&
      (inFrame a s 0x98 && (s.stack (48+0x98)).isSome) && true && true}

private theorem setup20_eq (a : Call) (s : Cpu) :
    tick a 0x20a s =
    let t := if evalCond .eq (flagsOfTest (smallFlag s)) then setup20 a s 0x243 else setup20 a s 0x22d
    if t.pc ≤ 0x20a then compact t else t := by rfl

private theorem setup22_eq (a : Call) (s : Cpu) :
    tick a 0x22d s =
    let n := s.slot 0x98 + 7
    {s with
      pc := 0x243
      r := updateReg (updateReg (updateReg (updateReg s.r .r8 (s.slot 0x98)) .r8 n) .rax n) .rax (n >>> 3)
      stack := fun i => if i == 48+0x48 then some (n >>> 3) else s.stack i
      flags := none
      ok := s.ok && (inFrame a s 0x98 && (s.stack (48+0x98)).isSome) && inFrame a s 0x48} := by rfl

private theorem smallFlag_eq {a : Call} {s : Cpu} (h : Frame a s) (sm : a.m < 2^64) :
    smallFlag s = w (if a.m ≤ 30 then 1 else 0) := by
  have yes : evalCond .ule (flagsOfSub (s.slot 0x98) 30) = decide (a.m ≤ 30) := by
    rw [Bool.eq_iff_iff]
    simp [evalCond, flagsOfSub, h.m.val, ← BitVec.toNat_inj, w, Nat.mod_eq_of_lt sm]
    omega
  simp only [smallFlag,yes,BitVec.and_or_distrib_right,BitVec.and_assoc,
    show ((0xffffffffffffff00 : W) &&& 255) = 0 by rfl]
  by_cases b : a.m ≤ 30
  · rw [decide_eq_true b,ite_eq_left b]; simp; rfl
  · rw [decide_eq_false b,ite_eq_right b]; simp

private theorem scale_nat (n k : Nat) : (w n <<< k) = w (2^k*n) := by
  rw [← BitVec.toNat_inj,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mul_comm]
  simp [w]

private theorem small_pitch {a : Call} {s : Cpu} (h : Frame a s) (b : a.m ≤ 30) :
    ((s.slot 0x98 + 7) >>> 3) = w a.pitch := by
  rw [h.m.val, Call.pitch, ite_eq_left b, ← BitVec.toNat_inj]
  simp only [w, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
    BitVec.toNat_ofNat, show (7:W).toNat = 7 by rfl]
  omega

private theorem pickPitch {a : Call} {s : Cpu} (hs : Start a s) (hm : 4 ≤ a.m) (sm : a.m < 2^64) :
    ∃ z, Gap a 2 s z ∧ Frame a z ∧ z.pc = 0x243 ∧ Has z 0x78 a.base ∧
      Has z 0x48 (w a.pitch) ∧ z.scratch = s.scratch ∧ z.r .rbx = a.xptr ∧
      z.r .r10 = w (if a.m ≤ 30 then 1 else 0) := by
  have pc := hs.pc.trans (ite_eq_right (by omega))
  have bit := smallFlag_eq hs.toFrame sm
  let t := setup20 a s (if a.m ≤ 30 then 0x22d else 0x243)
  have step : tick a 0x20a s = t := by
    rw [setup20_eq]
    dsimp only [t]
    rw [bit]
    split <;> rfl
  have ok : t.ok = true := by
    simp only [t,setup20,hs.ok,inFrame,hs.bp,hs.sp,beq_self_eq_true,
      show s.stack (48+0x98) = _ from hs.m, show s.stack (48+0xd0) = _ from hs.count]; rfl
  have ht : Frame a t := {hs.toFrame with ok := ok}
  have g : Gap a 1 s t := by
    refine .quiet (by rw [pc]; rfl) ?_
    simp [advance,hs.live,hs.ok,pc,step,ok]
  by_cases h : a.m ≤ 30
  · let z := tick a 0x22d t
    have pt : t.pc = 0x22d := ite_eq_left h
    have good : z.ok = true := by
      simp only [z,setup22_eq,ok,inFrame,ht.bp,ht.sp,beq_self_eq_true,
        show t.stack (48+0x98) = _ from ht.m]; rfl
    have g' : Gap a 1 t z := by
      refine .quiet (by rw [pt]; rfl) ?_
      simp [advance,ht.live,ok,pt,show (tick a 0x22d t).ok = _ from good]; rfl
    refine ⟨z,g.cat g',?_,rfl,hs.dst,?_,rfl,hs.xptr,bit⟩
    · exact {ht with ok := good}
    · change some ((t.slot 0x98 + 7) >>> 3) = some (w a.pitch)
      rw [small_pitch ht h]
  · refine ⟨t,g.mono (by decide),ht,ite_eq_right h,hs.dst,?_,rfl,hs.xptr,bit⟩
    change some (s.slot 0xd0 <<< 3) = some (w a.pitch)
    rw [hs.count.val,scale_nat,Call.pitch,ite_eq_right h]

theorem profile_init (laws : MemoryRules) {a : Call} {s : Cpu}
    (hv : a.valid = true) (hm : 4 ≤ a.m) (hs : Start a s) :
    ∃ t, Gap a 16 s t ∧ Tables a t ∧ t.scratch = s.scratch ∧ t.pc = 0x26d ∧
      t.r .rbx = a.xptr ∧ t.r .r9 = 0 ∧ t.r .r11 = w (4 * a.pitch) ∧
      t.r .r10 = w (if a.m ≤ 30 then 1 else 0) := by
  obtain ⟨_,_,_,_⟩ := laws.extent hv
  obtain ⟨z,g,hz,pc,dst,pitch,buf,bx,ten⟩ := pickPitch hs hm (by omega)
  let t := tick a 0x243 z
  have ok : t.ok = true := by
    change (z.ok && (inFrame a z 0x48 && (z.stack (48+0x48)).isSome) &&
      (inFrame a z 0x48 && (z.stack (48+0x48)).isSome) && inFrame a z 0x38 &&
      (inFrame a z 0x50 && (z.stack (48+0x50)).isSome) && inFrame a z 0x58 &&
      (inFrame a z 0x48 && (z.stack (48+0x48)).isSome)) = true
    simp only [hz.ok,inFrame,hz.bp,hz.sp,beq_self_eq_true,
      show z.stack (48+0x48) = _ from pitch,show z.stack (48+0x50) = _ from hz.base]; rfl
  have step : Gap a 1 z t := by
    refine .quiet (by rw [pc]; rfl) ?_
    simp [advance,hz.live,hz.ok,pc,show (tick a 0x243 z).ok = _ from ok]; rfl
  have frame : Frame a t := {hz with ok := ok}
  refine ⟨t,(g.cat step).mono (by decide),⟨frame,dst,pitch,?_,?_⟩,buf,rfl,bx,rfl,?_,ten⟩
  · change some (z.slot 0x48 <<< 5) = some (w (32*a.pitch))
    rw [pitch.val,scale_nat]
  · change some (z.slot 0x50 + (z.slot 0x48 <<< 4)) = some (a.base + w (16*a.pitch))
    rw [hz.base.val,pitch.val,scale_nat]
  · change z.slot 0x48 <<< 2 = w (4*a.pitch)
    rw [pitch.val,scale_nat]

-- Both profiling loops read a byte, compute the two bucket addresses
-- and read both old words *before* overwriting either. Only the lane
-- arithmetic and the width of the two loads and stores differ.
namespace Mark

private def before (small : Bool) : List Inst :=
  [.load true .r9 ⟨.rbx, some .r8, 0⟩,
   .reg (.movRR .r10 .r9),
   .reg (.aluRI8 .band .r10 15),
   .reg (.movRR .r11 .r9),
   .reg (.shiftImm8 .shr .r11 4),
   .reg (.movRR .rdi .r10),
   .load false .rcx ⟨.rbp, none, -0x48⟩,
   .reg (.imulRR .rdi .rcx),
   .reg (.movRR .rsi .r11),
   .load false .rcx ⟨.rbp, none, -0x48⟩,
   .reg (.imulRR .rsi .rcx)] ++
  (if small then [.reg (.movRR .r9 .r8),
                  .reg (.shiftImm8 .shr .r9 3)]
   else [.reg (.movRR .r10 .r8),
         .reg (.shiftImm8 .shr .r10 6),
         .reg (.movRR .r9 .r10),
         .reg (.shiftImm8 .shl .r9 3)]) ++
  [.reg (.movRR .r11 .r8),
   .reg (.aluRI8 .band .r11 (if small then 7 else 63)),
   .reg (.movRR .rcx .r11),
   .reg (.movImm32Z .r10 1),
   .reg (.shiftCl .shl .r10),
   .lea .r11 ⟨.rdi, some .r9, 0⟩,
   .lea .rdi ⟨.rsi, some .r9, 0⟩,
   .load false .rdx ⟨.rbp, none, -0x50⟩,
   .load small .r9 ⟨.rdx, some .r11, 0⟩,
   .load false .rdx ⟨.rbp, none, -0x58⟩,
   .load small .rsi ⟨.rdx, some .rdi, 0⟩,
   .reg (.movRR .r12 .r9),
   .reg (.aluRR .bor .r12 .r10),
   .reg (.movRR .r9 .rsi),
   .reg (.aluRR .bor .r9 .r10),
   .load false .rdx ⟨.rbp, none, -0x50⟩]

private def after (small : Bool) : List Inst :=
  [.store small ⟨.rdx, some .r11, 0⟩ .r12,
   .load false .rdx ⟨.rbp, none, -0x58⟩,
   .store small ⟨.rdx, some .rdi, 0⟩ .r9,
   .reg (.incReg .r8),
   .reg (.jmpRel32 (if small then 0xffffff70 else 0xffffff6a))]

private def markCode (k : Bool) : Code :=
  ⟨if k then 0x2b2 else 0x34a, if k then 0x332 else 0x3d0, before k ++ after k⟩

private theorem code_eq (k : Bool) : atPC (if k then 0x2b2 else 0x34a) = some (markCode k) := by
  cases k <;> rfl

private def prepare (a : Call) (s : Cpu) (k : Bool) :=
  (before k).foldl (step a) {s with pc := if k then 0x332 else 0x3d0}

private def stores (a : Call) (s : Cpu) (small : Bool) : Cpu :=
  let t := storeHeap a s (s.r .rdx + s.r .r11) (s.r .r12) small
  let t := step a t (.load false .rdx ⟨.rbp, none, -0x58⟩)
  let t := storeHeap a t (t.r .rdx + t.r .rdi) (t.r .r9) small
  let t := step a t (.reg (.incReg .r8))
  step a t (.reg (.jmpRel32 (if small then 0xffffff70 else 0xffffff6a)))

private theorem stores_eq (a : Call) (s : Cpu) (k : Bool) :
    (after k).foldl (step a) s = stores a s k := by cases k <;> rfl

private def body (a : Call) (s : Cpu) (small : Bool) : Cpu :=
  let t := stores a (prepare a s small) small
  if t.pc ≤ (if small then 0x2b2 else 0x34a) then compact t else t

private theorem body_eq (a : Call) (s : Cpu) (small : Bool) :
    tick a (if small then 0x2b2 else 0x34a) s = body a s small := by
  rw [tick, code_eq]
  simp only [evalCode,markCode,List.foldl_append,stores_eq]
  rfl

private def src (a : Call) (s : Cpu) := loadHeap a s (s.r .rbx + s.r .r8) true
private def offset (i : W) (small : Bool) := if small then i >>> 3 else (i >>> 6) <<< 3
private def markBit (i : W) (small : Bool) :=
  evalShiftOp .shl 1 (i &&& (if small then 7 else 63)).toNat
private def low (a : Call) (s : Cpu) (small : Bool) :=
  ((src a s).getD 0 &&& 15) * s.slot 0x48 + offset (s.r .r8) small
private def high (a : Call) (s : Cpu) (small : Bool) :=
  ((src a s).getD 0 >>> 4) * s.slot 0x48 + offset (s.r .r8) small
private def slotOk (a : Call) (s : Cpu) (d : Nat) := inFrame a s d && (s.stack (48+d)).isSome
private def oldL (a : Call) (s : Cpu) (small : Bool) :=
  loadHeap a s (s.slot 0x50 + low a s small) small
private def oldH (a : Call) (s : Cpu) (small : Bool) :=
  loadHeap a s (s.slot 0x58 + high a s small) small

private theorem guards (a : Call) (s : Cpu) (k : Bool) :
    (prepare a s k).ok = (s.ok && (src a s).isSome && slotOk a s 0x48 && slotOk a s 0x48 &&
      slotOk a s 0x50 && (oldL a s k).isSome && slotOk a s 0x58 && (oldH a s k).isSome &&
      slotOk a s 0x50) := by cases k <;> rfl

private theorem valueL (a : Call) (s : Cpu) (k : Bool) :
    (prepare a s k).r .r12 = (oldL a s k).getD 0 ||| markBit (s.r .r8) k := by cases k <;> rfl
private theorem valueH (a : Call) (s : Cpu) (k : Bool) :
    (prepare a s k).r .r9 = (oldH a s k).getD 0 ||| markBit (s.r .r8) k := by cases k <;> rfl
private theorem addrL (a : Call) (s : Cpu) (k : Bool) :
    (prepare a s k).r .rdx + (prepare a s k).r .r11 = s.slot 0x50 + low a s k := by cases k <;> rfl
private theorem addrH (a : Call) (s : Cpu) (k : Bool) :
    (prepare a s k).slot 0x58 + (prepare a s k).r .rdi = s.slot 0x58 + high a s k := by cases k <;> rfl

private theorem w_add (x y : Nat) : w x + w y = w (x + y) := (BitVec.ofNat_add x y).symm
private theorem w_mul (x y : Nat) : w x * w y = w (x * y) := (BitVec.ofNat_mul x y).symm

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

private theorem shr_ofNat (p k : Nat) (h : p < 2^64) :
    (w p : W) >>> k = w (p / 2^k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self p (2^k)) h)]

private theorem mark_pos {i : Nat} {a : Call} {k : Bool}
    (hk : k = decide (a.m ≤ 30)) (hi : i < 2^64) :
    offset (w i) k = w (a.pos i) ∧ markBit (w i) k = a.mark i := by
  subst k
  by_cases h : a.m ≤ 30
  · simp only [offset,h,decide_true,↓reduceIte,shr_ofNat i 3 hi,Call.pos,markBit,evalShiftOp,Call.mark]
    have e : ((w i) &&& 7).toNat = i % 8 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
        show (7:W).toNat = 2^3-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [e,Nat.mod_eq_of_lt (show i % 8 < 64 by omega)]
    exact ⟨trivial,rfl⟩
  · simp only [offset,h,decide_false,Bool.false_eq_true,↓reduceIte,shr_ofNat i 6 hi,scale_nat,
      Call.pos,markBit,evalShiftOp,Call.mark]
    have e : ((w i) &&& 63).toNat = i % 64 := by
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi,
        show (63:W).toNat = 2^6-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [e,Nat.mod_mod]
    exact ⟨trivial,rfl⟩

private theorem prepared {k : Bool} {a : Call} {s : Cpu} (h : Tables a s)
    (ok : (prepare a s k).ok = true) : Tables a (prepare a s k) := by
  cases k <;> exact {h with ok := ok}

private theorem preserves (k : Bool) (a : Call) (s : Cpu) :
    (prepare a s k).scratch = s.scratch ∧ (prepare a s k).stack = s.stack ∧
    (prepare a s k).r .r8 = s.r .r8 ∧ (prepare a s k).r .rbx = s.r .rbx ∧
    (prepare a s k).pc = (if k then 0x332 else 0x3d0) := by
  cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

private theorem store_effect (laws : MemoryRules) {a : Call} {s : Cpu} {k : Bool}
    {l h : Nat} {vl vh : W} (hv : a.valid = true) (hs : Tables a s)
    (hl : s.r .rdx + s.r .r11 = a.base + w l) (hh : s.slot 0x58 + s.r .rdi = a.base + w h)
    (vx : s.r .r12 = vl) (vy : s.r .r9 = vh)
    (bl : l+(if k then 1 else 8) ≤ a.space) (bh : h+(if k then 1 else 8) ≤ a.space)
    (pc : s.pc = (if k then 0x332 else 0x3d0)) :
    let t := stores a s k
    t.pc = (if k then 0x2a2 else 0x33a) ∧ t.ok = true ∧ t.returned = none ∧
    t.r .rbx = s.r .rbx ∧ t.r .r8 = s.r .r8 + 1 ∧
    t.scratch = writeBytes h vh (if k then 1 else 8) (writeBytes l vl (if k then 1 else 8) s.scratch) ∧
    t.stack = s.stack ∧ t.r .rbp = s.r .rbp ∧ t.r .rsp = s.r .rsp := by
  let z := {s with scratch := writeBytes l vl (if k then 1 else 8) s.scratch}
  let t := step a z (.load false .rdx ⟨.rbp, none, -0x58⟩)
  have addr : t.r .rdx + t.r .rdi = a.base + w h := hh
  have good : t.ok = true := by
    change (s.ok && slotOk a s 0x58) = true
    simp only [slotOk,inFrame,hs.sp,hs.bp,hs.ok,beq_self_eq_true,show s.stack (48+0x58) = _ from hs.high]
    rfl
  have sz : t.scratch.size = a.space := (laws.size _ _ _ _).trans hs.size
  let u := {t with scratch := writeBytes h vh (if k then 1 else 8) t.scratch}
  have e : stores a s k = step a (step a u (.reg (.incReg .r8)))
      (.reg (.jmpRel32 (if k then 0xffffff70 else 0xffffff6a))) := by
    unfold stores
    rw [hl,vx,laws.store hv _ hs.size l vl k bl]
    change step a (step a (storeHeap a t (t.r .rdx + t.r .rdi) (t.r .r9) k) _) _ = _
    rw [addr,show t.r .r9 = vh from vy,laws.store hv _ sz h vh k bh]
  dsimp only
  rw [e]
  have br : applyRel32 u.pc (if k then 0xffffff70 else 0xffffff6a) = some (if k then 0x2a2 else 0x33a) := by
    change applyRel32 s.pc _ = _
    rw [pc]; cases k <;> rfl
  have jmp : ∀ (r : Cpu) (d : BitVec 32) (p : Nat), applyRel32 r.pc d = some p →
      step a r (.reg (.jmpRel32 d)) = {r with pc := p} := by
    intro r d p rel
    change (match applyRel32 r.pc d with | some n => {r with pc := n} | none => {r with ok := false}) = _
    rw [rel]
  rw [jmp (step a u (.reg (.incReg .r8))) _ _ br]
  exact ⟨rfl,good,hs.live,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem markBody (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {b : UInt8}
    (hv : a.valid = true) {k : Bool} (hk : k = decide (a.m ≤ 30)) (hi : i < a.m) (hxb : a.x[i]? = some b)
    (hs : Tables a s) (hbx : s.r .rbx = a.xptr) (h8 : s.r .r8 = w i) (hpc : s.pc = (if k then 0x2b2 else 0x34a))
    {x y : W}
    (hx : loadBytes s.scratch (a.lowPos b i) (if k then 1 else 8) = some x)
    (hy : loadBytes s.scratch (a.highPos b i) (if k then 1 else 8) = some y)
    (hlob : a.lowPos b i + (if k then 1 else 8) ≤ a.space) (hhib : a.highPos b i + (if k then 1 else 8) ≤ a.space) :
    ∃ t, advance a s = some t ∧ t.pc = (if k then 0x2a2 else 0x33a) ∧ t.ok = true ∧ t.returned = none ∧
      t.r .rbx = a.xptr ∧ t.r .r8 = w (i+1) ∧
      t.scratch = writeBytes (a.highPos b i) (y ||| a.mark i) (if k then 1 else 8)
        (writeBytes (a.lowPos b i) (x ||| a.mark i) (if k then 1 else 8) s.scratch) ∧
      (∀ d, d % 8 = 0 → d ≤ 272 → t.stack d = s.stack d) ∧
      t.r .rbp = s.r .rbp ∧ t.r .rsp = s.r .rsp := by
  have small : i < 2^64 := by obtain ⟨_,_,_,_⟩ := laws.extent hv; omega
  obtain ⟨off,bit⟩ := mark_pos hk small
  have inB : src a s = some (byteW b) := by rw [src,hbx,h8]; exact laws.readX hv s hxb
  have l : s.slot 0x50 + low a s k = a.base + w (a.lowPos b i) := by
    rw [low,inB,Option.getD_some,hs.base.val,hs.pitch.val,h8,off,low_nibble,w_mul,w_add]; rfl
  have h : s.slot 0x58 + high a s k = a.base + w (a.highPos b i) := by
    rw [high,inB,Option.getD_some,hs.high.val,hs.pitch.val,h8,off,high_nibble,w_mul,
      BitVec.add_assoc,w_add,w_add,← Nat.add_assoc]; rfl
  have hl : oldL a s k = some x := by
    rw [oldL,l,laws.read hv s (by split at hlob <;> omega)]; exact hx
  have hh : oldH a s k = some y := by
    rw [oldH,h,laws.read hv s (by split at hhib <;> omega)]; exact hy
  have good : (prepare a s k).ok = true := by
    simp only [guards,hs.ok,inB,hl,hh,slotOk,inFrame,hs.sp,hs.bp,beq_self_eq_true,
      show s.stack (48+0x48) = _ from hs.pitch,show s.stack (48+0x50) = _ from hs.base,
      show s.stack (48+0x58) = _ from hs.high]; rfl
  have vx : (prepare a s k).r .r12 = x ||| a.mark i := by rw [valueL,h8,bit,hl]; rfl
  have vy : (prepare a s k).r .r9 = y ||| a.mark i := by rw [valueH,h8,bit,hh]; rfl
  obtain ⟨scratch,stack,it,bx,pc⟩ := preserves k a s
  have pre := prepared hs good
  let t := stores a (prepare a s k) k
  obtain ⟨dest,ok,live,bx',it',buf,stk,bp,sp⟩ := store_effect laws hv pre
    ((addrL a s k).trans l) ((addrH a s k).trans h) vx vy hlob hhib pc
  have le : t.pc ≤ (if k then 0x2b2 else 0x34a) := by
    rw [show t.pc = _ from dest]; cases k <;> decide
  have eq : tick a s.pc s = compact t := by rw [hpc,body_eq,body]; exact ite_eq_left le
  have reg := (compact_preserves t 0 (by decide) (by decide)).1
  refine ⟨compact t,?_,dest,ok,live,?_,?_,?_,?_,?_,?_⟩
  · simp [advance,hs.ok,hs.live,eq,show (compact t).ok = true from ok]
  · rw [reg]; exact bx'.trans (bx.trans hbx)
  · rw [reg,show t.r .r8 = _ from it',it,h8,add_one]
  · rw [scratch] at buf; exact buf
  · intro d align bd
    rw [(compact_preserves t d align bd).2,show t.stack = _ from stk,stack]
  · rw [reg]; exact bp.trans (pre.bp.trans hs.bp.symm)
  · rw [reg]; exact sp.trans (pre.sp.trans hs.sp.symm)

end Mark

theorem markBodyCompact (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {b : UInt8}
    (hv : a.valid = true) (hc : a.m ≤ 30) (hi : i < a.m) (hxb : a.x[i]? = some b)
    (hs : Tables a s) (hbx : s.r .rbx = a.xptr) (h8 : s.r .r8 = w i) (hpc : s.pc = 0x2b2)
    {x y : W}
    (hx : loadBytes s.scratch (a.lowPos b i) 1 = some x)
    (hy : loadBytes s.scratch (a.highPos b i) 1 = some y)
    (hlob : a.lowPos b i + 1 ≤ a.space) (hhib : a.highPos b i + 1 ≤ a.space) :
    ∃ t, advance a s = some t ∧ t.pc = 0x2a2 ∧ t.ok = true ∧ t.returned = none ∧
      t.r .rbx = a.xptr ∧ t.r .r8 = w (i+1) ∧
      t.scratch = writeBytes (a.highPos b i) (y ||| a.mark i) 1
        (writeBytes (a.lowPos b i) (x ||| a.mark i) 1 s.scratch) ∧
      (∀ d, d % 8 = 0 → d ≤ 272 → t.stack d = s.stack d) ∧
      t.r .rbp = s.r .rbp ∧ t.r .rsp = s.r .rsp :=
  Mark.markBody laws hv (k := true) (by simp [hc]) hi hxb hs hbx h8 hpc hx hy hlob hhib

theorem markBodyFull (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {b : UInt8}
    (hv : a.valid = true) (hc : ¬a.m ≤ 30) (hi : i < a.m) (hxb : a.x[i]? = some b)
    (hs : Tables a s) (hbx : s.r .rbx = a.xptr) (h8 : s.r .r8 = w i) (hpc : s.pc = 0x34a)
    {x y : W}
    (hx : loadBytes s.scratch (a.lowPos b i) 8 = some x)
    (hy : loadBytes s.scratch (a.highPos b i) 8 = some y)
    (hlob : a.lowPos b i + 8 ≤ a.space) (hhib : a.highPos b i + 8 ≤ a.space) :
    ∃ t, advance a s = some t ∧ t.pc = 0x33a ∧ t.ok = true ∧ t.returned = none ∧
      t.r .rbx = a.xptr ∧ t.r .r8 = w (i+1) ∧
      t.scratch = writeBytes (a.highPos b i) (y ||| a.mark i) 8
        (writeBytes (a.lowPos b i) (x ||| a.mark i) 8 s.scratch) ∧
      (∀ d, d % 8 = 0 → d ≤ 272 → t.stack d = s.stack d) ∧
      t.r .rbp = s.r .rbp ∧ t.r .rsp = s.r .rsp :=
  Mark.markBody laws hv (k := false) (by simp [hc]) hi hxb hs hbx h8 hpc hx hy hlob hhib

end NobleByteLev.Blocks.Native
