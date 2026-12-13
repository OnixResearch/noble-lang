import NobleBlocksCuts

/-! Construction of the profile tables (0x20a → 0x3d0) from `Call.valid` alone.
The seed loop zeroes `4*pitch` qwords (plus one extra in the compact layout),
then marks one bit per input byte in the low and high bucket tables. -/
set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

private theorem add_ofNat (p q : Nat) : (w p : W) + w q = w (p+q) :=
  (BitVec.ofNat_add p q).symm

private theorem shl_ofNat (p k : Nat) (hp : p < 2^64) :
    (w p : W) <<< k = w (p * 2^k) := by
  show BitVec.ofNat 64 ((w p).toNat <<< k) = BitVec.ofNat 64 (p * 2^k)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.shiftLeft_eq]

private def shrink (s : Cpu) (pc : Nat) : Cpu := if s.pc ≤ pc then compact s else s

private def c26 (s : Cpu) : Cpu :=
  {s with pc := 0x272, flags := some (flagsOfSub (s.r .r9) (s.r .r11))}
private def j26 (s : Cpu) (to : Nat) : Cpu :=
  {c26 s with pc := to, ok := (c26 s).ok && true}

private theorem tick26d_eq (a : Call) (s : Cpu) :
    tick a 0x26d s =
      shrink (if evalCond .uge ((c26 s).flags.getD X86Flags.zero)
        then j26 s 0x288 else j26 s 0x272) 0x26d := by rfl

private def c288 (s : Cpu) : Cpu := {s with flags := some (flagsOfTest (s.r .r10))}
private def j288 (s : Cpu) (to : Nat) : Cpu :=
  {c288 s with pc := to, ok := (c288 s).ok && true}

private theorem tick288_eq (a : Call) (s : Cpu) :
    tick a 0x288 s =
      shrink (if evalCond .eq ((c288 s).flags.getD X86Flags.zero)
        then j288 s 0x337 else j288 s 0x291) 0x288 := by rfl

private def c2a2 (a : Call) (s : Cpu) : Cpu :=
  let u := step a s (Inst.load false .rcx ⟨.rbp, none, 0xffffffffffffff68#64⟩)
  {u with flags := some (flagsOfSub (u.r .r8) (u.r .rcx))}
private def j2a2 (a : Call) (s : Cpu) (to : Nat) : Cpu :=
  {c2a2 a s with pc := to, ok := (c2a2 a s).ok && true}

private theorem tick2a2_eq (a : Call) (s : Cpu) :
    tick a 0x2a2 s =
      shrink (if evalCond .uge ((c2a2 a s).flags.getD X86Flags.zero)
        then j2a2 a s 0x332 else j2a2 a s 0x2b2) 0x2a2 := by rfl

private theorem tick33a_eq (a : Call) (s : Cpu) :
    tick a 0x33a s =
      shrink (if evalCond .uge ((c2a2 a s).flags.getD X86Flags.zero)
        then j2a2 a s 0x3d0 else j2a2 a s 0x34a) 0x33a := by rfl

private theorem tick332_eq (a : Call) (s : Cpu) :
    tick a 0x332 s = {s with pc := 0x3d0} := by rfl

private theorem tick337_eq (a : Call) (s : Cpu) :
    tick a 0x337 s = {s with pc := 0x33a, r := updateReg s.r .r8 0, flags := none} := by rfl
private theorem store_q0 (laws : MemoryRules) (a : Call) (s : Cpu)
    (idx src : Gpr) (i : Nat)
    (hv : a.valid = true) (hb : s.r .rdx = a.base) (hi : s.r idx = w i)
    (hsz : s.scratch.size = a.space) (hbnd : i + 8 ≤ a.space) :
    step a s (.store false ⟨.rdx, some idx, 0⟩ src) =
      {s with scratch := writeBytes i (s.r src) 8 s.scratch} := by
  have hcond : (Gpr.rdx == Gpr.rbp && (some idx).isNone && !false) = false := rfl
  simp only [step, hcond, Bool.false_eq_true, ite_false]
  change storeHeap a s (s.r .rdx + s.r idx) (s.r src) false =
      {s with scratch := writeBytes i (s.r src) 8 s.scratch}
  rw [hb, hi]
  rw [laws.store hv s hsz i (s.r src) false hbnd]
  rfl

/-! ## Zeroing body at 0x272 -/

private def pre272 : List Inst :=
  [Inst.reg (X86Inst.movRR .r8 .r9),
   Inst.reg (X86Inst.shiftImm8 .shl .r8 3),
   Inst.load false .rdx ⟨.rbp, none, 0xffffffffffffffb0#64⟩,
   Inst.reg (X86Inst.xorSelf32 .rax)]
private def suf272 : List Inst :=
  [Inst.reg (X86Inst.incReg .r9),
   Inst.reg (X86Inst.jmpRel32 0xffffffe5#32)]
private def code272 : Code := ⟨626, 648,
  pre272 ++ [Inst.store false ⟨.rdx, some .r8, 0⟩ .rax] ++ suf272⟩
private theorem at272 : atPC 626 = some code272 := by rfl

private def s272 (a : Call) (s : Cpu) : Cpu := List.foldl (step a) {s with pc := 648} pre272
private def post272 (a : Call) (s : Cpu) (j : Nat) : Cpu :=
  {(s272 a s) with scratch := writeBytes (8*j) ((s272 a s).r .rax) 8 (s272 a s).scratch}
private def fin272 (a : Call) (s : Cpu) (j : Nat) : Cpu :=
  List.foldl (step a) (post272 a s j) suf272

private theorem eval272 (laws : MemoryRules) (a : Call) (s : Cpu) (j : Nat)
    (hv : a.valid = true) (hb : s.slot 0x50 = a.base) (h9 : s.r .r9 = w j)
    (hsz : s.scratch.size = a.space) (hbnd : 8*j + 8 ≤ a.space) (hj : j < 2^61) :
    evalCode a code272 s = fin272 a s j := by
  have hb4 : (s272 a s).r .rdx = a.base := by
    rw [show (s272 a s).r .rdx = s.slot 0x50 from rfl, hb]
  have hi4 : (s272 a s).r .r8 = w (8*j) := by
    rw [show (s272 a s).r .r8 = s.r .r9 <<< 3 from rfl, h9, shl_ofNat j 3 (by omega)]
    congr 1
    omega
  have hsz4 : (s272 a s).scratch.size = a.space := by
    rw [show (s272 a s).scratch = s.scratch from rfl, hsz]
  have hstore : step a (s272 a s) (Inst.store false ⟨.rdx, some .r8, 0⟩ .rax) = post272 a s j := by
    exact store_q0 laws a (s272 a s) .r8 .rax (8*j) hv hb4 hi4 hsz4 hbnd
  simp only [evalCode]
  change List.foldl (step a) {s with pc := 648}
      (pre272 ++ [Inst.store false ⟨.rdx, some .r8, 0⟩ .rax] ++ suf272) = _
  rw [List.foldl_append, List.foldl_append]
  rw [show List.foldl (step a) (List.foldl (step a) {s with pc := 648} pre272)
        [Inst.store false ⟨.rdx, some .r8, 0⟩ .rax] =
      step a (s272 a s) (Inst.store false ⟨.rdx, some .r8, 0⟩ .rax) from rfl]
  rw [hstore]
  rfl

private theorem tick272 (laws : MemoryRules) (a : Call) (s : Cpu) (j : Nat)
    (hv : a.valid = true) (hb : s.slot 0x50 = a.base) (h9 : s.r .r9 = w j)
    (hsz : s.scratch.size = a.space) (hbnd : 8*j + 8 ≤ a.space) (hj : j < 2^61) :
    tick a 0x272 s = compact (fin272 a s j) := by
  have ht : tick a 0x272 s =
      (if (evalCode a code272 s).pc ≤ 626 then compact (evalCode a code272 s)
        else evalCode a code272 s) := by
    unfold tick
    rw [show atPC 626 = some code272 from rfl]
  rw [ht, eval272 laws a s j hv hb h9 hsz hbnd hj]
  rfl

/-! ## Extra zero at 0x291 (compact layout only) -/

private def pre291 : List Inst :=
  [Inst.load false .rdx ⟨.rbp, none, 0xffffffffffffffb0#64⟩,
   Inst.load false .rcx ⟨.rbp, none, 0xffffffffffffffc8#64⟩,
   Inst.reg (X86Inst.xorSelf32 .rax)]
private def suf291 : List Inst := [Inst.reg (X86Inst.xorSelf32 .r8)]
private def code291 : Code := ⟨657, 674,
  pre291 ++ [Inst.store false ⟨.rdx, some .rcx, 0⟩ .rax] ++ suf291⟩
private theorem at291 : atPC 657 = some code291 := by rfl

private def s291 (a : Call) (s : Cpu) : Cpu := List.foldl (step a) {s with pc := 674} pre291
private def post291 (a : Call) (s : Cpu) (i : Nat) : Cpu :=
  {(s291 a s) with scratch := writeBytes i ((s291 a s).r .rax) 8 (s291 a s).scratch}
private def fin291 (a : Call) (s : Cpu) (i : Nat) : Cpu :=
  List.foldl (step a) (post291 a s i) suf291

private theorem eval291 (laws : MemoryRules) (a : Call) (s : Cpu) (i : Nat)
    (hv : a.valid = true) (hb : s.slot 0x50 = a.base) (h38 : s.slot 0x38 = w i)
    (hsz : s.scratch.size = a.space) (hbnd : i + 8 ≤ a.space) :
    evalCode a code291 s = fin291 a s i := by
  have hb4 : (s291 a s).r .rdx = a.base := by
    rw [show (s291 a s).r .rdx = s.slot 0x50 from rfl, hb]
  have hi4 : (s291 a s).r .rcx = w i := by
    rw [show (s291 a s).r .rcx = s.slot 0x38 from rfl, h38]
  have hsz4 : (s291 a s).scratch.size = a.space := by
    rw [show (s291 a s).scratch = s.scratch from rfl, hsz]
  have hstore : step a (s291 a s) (Inst.store false ⟨.rdx, some .rcx, 0⟩ .rax) = post291 a s i := by
    exact store_q0 laws a (s291 a s) .rcx .rax i hv hb4 hi4 hsz4 hbnd
  simp only [evalCode]
  change List.foldl (step a) {s with pc := 674}
      (pre291 ++ [Inst.store false ⟨.rdx, some .rcx, 0⟩ .rax] ++ suf291) = _
  rw [List.foldl_append, List.foldl_append]
  rw [show List.foldl (step a) (List.foldl (step a) {s with pc := 674} pre291)
        [Inst.store false ⟨.rdx, some .rcx, 0⟩ .rax] =
      step a (s291 a s) (Inst.store false ⟨.rdx, some .rcx, 0⟩ .rax) from rfl]
  rw [hstore]
  rfl

private theorem tick291 (laws : MemoryRules) (a : Call) (s : Cpu) (i : Nat)
    (hv : a.valid = true) (hb : s.slot 0x50 = a.base) (h38 : s.slot 0x38 = w i)
    (hsz : s.scratch.size = a.space) (hbnd : i + 8 ≤ a.space) :
    tick a 0x291 s = fin291 a s i := by
  have ht : tick a 0x291 s =
      (if (evalCode a code291 s).pc ≤ 657 then compact (evalCode a code291 s)
        else evalCode a code291 s) := by
    unfold tick
    rw [show atPC 657 = some code291 from rfl]
  rw [ht, eval291 laws a s i hv hb h38 hsz hbnd]
  rfl


private theorem carryTables {s t : Cpu} {a : Call} (hs : Tables a s) (ok : t.ok = true)
    (live : t.returned = none) (size : t.scratch.size = a.space)
    (stack : ∀ d, d%8 = 0 → d ≤ 272 → t.stack d = s.stack d)
    (bp : t.r .rbp = s.r .rbp) (sp : t.r .rsp = s.r .rsp) : Tables a t := by
  have saved {d : Nat} {v : W} (slot : Has s d v) (hd : d%8 = 0 ∧ d ≤ 224) : Has t d v := by
    unfold Has; rw [stack _ (by omega) (by omega)]; exact slot
  exact {
    ok,live,size,bp := bp.trans hs.bp, sp := sp.trans hs.sp,
    bx := (stack 8 (by decide) (by decide)).trans hs.bx,
    r12 := (stack 16 (by decide) (by decide)).trans hs.r12,
    r13 := (stack 24 (by decide) (by decide)).trans hs.r13,
    r14 := (stack 32 (by decide) (by decide)).trans hs.r14,
    r15 := (stack 40 (by decide) (by decide)).trans hs.r15,
    rbp := (stack 48 (by decide) (by decide)).trans hs.rbp,
    m := saved hs.m (by decide),
    n := saved hs.n (by decide),
    prev := saved hs.prev (by decide),
    whole := saved hs.whole (by decide),
    count := saved hs.count (by decide),
    base := saved hs.base (by decide),
    yptr := saved hs.yptr (by decide),
    dst := saved hs.dst (by decide),
    pitch := saved hs.pitch (by decide),
    bytes := saved hs.bytes (by decide),
    high := saved hs.high (by decide)}

private theorem stepGap {s t : Cpu} {a : Call} {pc : Nat} (hs : Tables a s) (pos : s.pc = pc)
    (quiet : event pc = false) (eq : tick a pc s = t) (ok : t.ok = true) : Gap a 1 s t := by
  exact .quiet (by rw [pos,quiet]) (by simp [advance,pos,eq,hs.ok,hs.live,ok])

private theorem uge {i j : Nat} (hi : i < 2^64) (hj : j < 2^64) :
    evalCond .uge (flagsOfSub (w i) (w j)) = decide (j ≤ i) := by
  rw [Bool.eq_iff_iff]
  simp [evalCond,flagsOfSub,w,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

private theorem cleared_succ (laws : MemoryRules) {buf : Buf} {j : Nat}
    (h : Cleared buf j) (le : 8*j+8 ≤ buf.size) :
    Cleared (writeBytes (8*j) 0 8 buf) (j+1) := by
  intro i hi
  by_cases e : i = j
  · subst i; exact laws.roundtrip 0 le
  · rw [laws.preserve _ _ _ _ _ _ (.inr (by omega))]; exact h i (by omega)

private structure Clear (a : Call) (s : Cpu) (j : Nat) : Prop extends Tables a s where
  ptr : s.r .rbx = a.xptr
  count9 : s.r .r9 = w j
  limit : s.r .r11 = w (4*a.pitch)
  mode : s.r .r10 = w (if a.m ≤ 30 then 1 else 0)
  init : Cleared s.scratch j

private theorem compact_scratch (s : Cpu) : (compact s).scratch = s.scratch := rfl

private theorem after272_scratch (a : Call) (s : Cpu) (pc : s.pc = 0x288) :
    (List.foldl (step a) s suf272).scratch = s.scratch := by
  cases s with
  | mk pc' r fl st buf ok ret =>
    change pc' = 0x288 at pc
    subst pc'; rfl

private theorem after291_scratch (a : Call) (s : Cpu) :
    (List.foldl (step a) s suf291).scratch = s.scratch := rfl

private theorem clear_one (laws : MemoryRules) {a : Call} {s : Cpu} {j : Nat}
    (hv : a.valid = true) (hs : Clear a s j) (pos : s.pc = 0x272)
    (bound : 8*j+8 ≤ a.space) (small : j < 2^61) :
    ∃ t, Gap a 1 s t ∧ Clear a t (j+1) ∧ t.pc = 0x26d := by
  let t := fin272 a s j
  have eq := tick272 laws a s j hv hs.base.val hs.count9 hs.size bound small
  have ok : t.ok = true := by
    change (s.ok && (inFrame a s 0x50 && (s.stack (48+0x50)).isSome)) = true
    simp only [hs.ok,inFrame,hs.sp,hs.bp,beq_self_eq_true,show s.stack (48+0x50) = _ from hs.base]; rfl
  have reg := (compact_preserves t 0 (by decide) (by decide)).1
  have mem : (compact t).scratch = writeBytes (8*j) 0 8 s.scratch := by
    have mx : (compact t).scratch = (post272 a s j).scratch :=
      (compact_scratch t).trans (after272_scratch a _ rfl)
    have zx : (s272 a s).r .rax = 0 := rfl
    have same : (s272 a s).scratch = s.scratch := rfl
    rw [mx,post272]; dsimp only; rw [zx,same]
  have size : (compact t).scratch.size = a.space := by rw [mem,laws.size,hs.size]
  have ht : Tables a (compact t) := carryTables (t := compact t) hs.toTables ok hs.live size
    (fun d h le => (compact_preserves t d h le).2) (by rw [reg];rfl) (by rw [reg];rfl)
  refine ⟨compact t,stepGap hs.toTables pos rfl eq ok,⟨ht,?_,?_,?_,?_,?_⟩,rfl⟩
  · rw [reg]; exact hs.ptr
  · rw [reg]; change s.r .r9 + 1 = _
    rw [hs.count9,show (1:W) = w 1 by rfl,add_ofNat]
  · rw [reg]; exact hs.limit
  · rw [reg]; exact hs.mode
  · rw [mem]; exact cleared_succ laws hs.init (by rw [hs.size]; exact bound)

private theorem clear_loop (laws : MemoryRules) {a : Call} (hv : a.valid = true)
    (limit : 32*a.pitch + a.padding ≤ a.space) (rem : Nat) {s : Cpu} {j : Nat}
    (count : j+rem = 4*a.pitch) (hs : Clear a s j) (pos : s.pc = 0x26d) :
    ∃ t, Gap a (2*rem+1) s t ∧ Clear a t (4*a.pitch) ∧ t.pc = 0x288 := by
  have bound := (laws.extent hv).2.2
  have sz : 4*a.pitch < 2^61 := by unfold Call.space at limit; omega
  induction rem generalizing s j with
  | zero =>
    have cnt : j = 4*a.pitch := by omega
    subst j
    have eq : tick a 0x26d s = j26 s 0x288 := by
      rw [tick26d_eq,show (c26 s).flags.getD X86Flags.zero = flagsOfSub (s.r .r9) (s.r .r11) from rfl,
        hs.count9,hs.limit,uge (by omega) (by omega),ite_eq_left (by simp)]
      rfl
    have ok : (j26 s 0x288).ok = true := by change (s.ok && true) = true; rw [hs.ok];rfl
    exact ⟨_,stepGap hs.toTables pos rfl eq ok,{hs with ok := ok},rfl⟩
  | succ rem ih =>
    have eq : tick a 0x26d s = j26 s 0x272 := by
      rw [tick26d_eq,show (c26 s).flags.getD X86Flags.zero = flagsOfSub (s.r .r9) (s.r .r11) from rfl,
        hs.count9,hs.limit,uge (by omega) (by omega),ite_eq_right (by simp;omega)]
      rfl
    have ok : (j26 s 0x272).ok = true := by change (s.ok && true) = true; rw [hs.ok];rfl
    have hz : Clear a (j26 s 0x272) j := {hs with ok := ok}
    obtain ⟨u,g,hu,pu⟩ := clear_one laws hv hz rfl (by omega) (by omega)
    obtain ⟨t,path,ht,pc⟩ := ih (by omega) hu pu
    exact ⟨t,(((stepGap hs.toTables pos rfl eq ok).cat g).cat path).mono (by omega),ht,pc⟩

-- The two mark loops differ in width, guard and exit PC. Each iteration
-- discharges the two actual loads by applying the profile update invariant.
private def guardPC (a : Call) := if a.m ≤ 30 then 0x2a2 else 0x33a
private def bodyPC (a : Call) := if a.m ≤ 30 then 0x2b2 else 0x34a
private def exitPC (a : Call) := if a.m ≤ 30 then 0x332 else 0x3d0

private theorem mark_guard {a : Call} {s : Cpu} {j : Nat} (hs : Tables a s)
    (pos : s.pc = guardPC a) (curr : s.r .r8 = w j) (hi : j ≤ a.m) (sz : a.m < 2^64) :
    ∃ t, Gap a 1 s t ∧ Tables a t ∧ t.r .rbx = s.r .rbx ∧ t.r .r8 = w j ∧ t.scratch = s.scratch ∧
      t.pc = if j = a.m then exitPC a else bodyPC a := by
  let t := j2a2 a s (if j = a.m then exitPC a else bodyPC a)
  have ok : t.ok = true := by
    change (s.ok && (inFrame a s 0x98 && (s.stack (48+0x98)).isSome) && true) = true
    simp only [hs.ok,inFrame,hs.sp,hs.bp,beq_self_eq_true,show s.stack (48+0x98) = _ from hs.m]; rfl
  have cond : evalCond .uge ((c2a2 a s).flags.getD X86Flags.zero) = decide (j = a.m) := by
    change evalCond .uge (flagsOfSub (s.r .r8) (s.slot 0x98)) = _
    rw [curr,hs.m.val,uge (by omega) sz, Bool.eq_iff_iff]; simp; omega
  have eq : tick a (guardPC a) s = t := by
    by_cases compact : a.m ≤ 30
    · rw [guardPC,ite_eq_left compact,tick2a2_eq,cond]
      by_cases done : j = a.m <;> simp only [t,exitPC,bodyPC,compact,done,decide_true,decide_false,
        Bool.false_eq_true,↓reduceIte] <;> rfl
    · rw [guardPC,ite_eq_right compact,tick33a_eq,cond]
      by_cases done : j = a.m <;> simp only [t,exitPC,bodyPC,compact,done,decide_true,decide_false,
        Bool.false_eq_true,↓reduceIte] <;> rfl
  have q : event (guardPC a) = false := by unfold guardPC; split <;> rfl
  exact ⟨t,stepGap hs pos q eq ok,{hs with ok := ok},rfl,curr,rfl,rfl⟩

private theorem mark_step (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {seen : Nat → Buf → Prop}
    (hv : a.valid = true) (rules : ProfileRules a seen) (hi : i < a.m) (hs : Tables a s)
    (pos : s.pc = bodyPC a) (bx : s.r .rbx = a.xptr) (idx : s.r .r8 = w i) (ready : seen i s.scratch) :
    ∃ t, Gap a 1 s t ∧ Tables a t ∧ t.r .rbx = a.xptr ∧ t.r .r8 = w (i+1) ∧
      seen (i+1) t.scratch ∧ t.pc = guardPC a := by
  have ix : i < a.x.length := by rw [(laws.extent hv).1];exact hi
  obtain ⟨bl,bh,x,y,hx,hy,next⟩ := rules.update ready (List.getElem?_eq_getElem ix)
  have quiet : event s.pc = false := by rw [pos,bodyPC];split <;> rfl
  by_cases h : a.m ≤ 30
  · simp only [Call.unitSize,bodyPC,h,↓reduceIte] at bl bh hx hy next pos
    obtain ⟨t,step,pc,ok,live,ptr,it,buf,stack,bp,sp⟩ :=
      markBodyCompact laws hv h hi (List.getElem?_eq_getElem ix) hs bx idx pos hx hy bl bh
    have sz : t.scratch.size = a.space := by rw [buf,laws.size,laws.size,hs.size]
    exact ⟨t,.quiet quiet step,carryTables hs ok live sz stack bp sp,ptr,it,
      by rw [buf]; exact next,by simp [guardPC,h,pc]⟩
  · simp only [Call.unitSize,bodyPC,h,↓reduceIte] at bl bh hx hy next pos
    obtain ⟨t,step,pc,ok,live,ptr,it,buf,stack,bp,sp⟩ :=
      markBodyFull laws hv h hi (List.getElem?_eq_getElem ix) hs bx idx pos hx hy bl bh
    have sz : t.scratch.size = a.space := by rw [buf,laws.size,laws.size,hs.size]
    exact ⟨t,.quiet quiet step,carryTables hs ok live sz stack bp sp,ptr,it,
      by rw [buf]; exact next,by simp [guardPC,h,pc]⟩

private theorem mark_loop (laws : MemoryRules) {a : Call} {seen : Nat → Buf → Prop}
    (hv : a.valid = true) (rules : ProfileRules a seen) (rem : Nat) {s : Cpu} {i : Nat}
    (count : i+rem = a.m) (hs : Tables a s) (pos : s.pc = guardPC a)
    (bx : s.r .rbx = a.xptr) (idx : s.r .r8 = w i) (ready : seen i s.scratch) :
    ∃ t, Gap a (2*rem+2) s t ∧ Tables a t ∧ Lookup a t.scratch ∧ t.pc = 0x3d0 := by
  have sz : a.m < 2^64 := by obtain ⟨_,_,_,_⟩ := laws.extent hv; omega
  induction rem generalizing i s with
  | zero =>
    have e : i = a.m := by omega
    subst i
    obtain ⟨t,g,ht,_,_,buf,pc⟩ := mark_guard hs pos idx (by omega) sz
    have lk := rules.done t.scratch (buf.symm ▸ ready)
    by_cases h : a.m ≤ 30
    · simp [exitPC,h] at pc
      exact ⟨_,g.cat (stepGap ht pc rfl (tick332_eq a t) ht.ok),{ht with},lk,rfl⟩
    · simp [exitPC,h] at pc
      exact ⟨t,g.mono (by decide),ht,lk,pc⟩
  | succ rem ih =>
    obtain ⟨t,g,ht,ptr,it,buf,pc⟩ := mark_guard hs pos idx (by omega) sz
    rw [ite_eq_right (by omega)] at pc
    obtain ⟨u,h,hu,ptr',it',next,pu⟩ := mark_step laws hv rules (by omega) ht pc (ptr.trans bx) it (buf.symm ▸ ready)
    obtain ⟨z,rest,hz,lk,pz⟩ := ih (by omega) hu pu ptr' it' next
    exact ⟨z,((g.cat h).cat rest).mono (by omega),hz,lk,pz⟩

private theorem padding_step (laws : MemoryRules) {a : Call} {s : Cpu} (hv : a.valid = true)
    (hs : Clear a s (4*a.pitch)) (pos : s.pc = 0x291) (le : 32*a.pitch+8 ≤ a.space) :
    ∃ t, Gap a 1 s t ∧ Tables a t ∧ t.r .rbx = a.xptr ∧ t.r .r8 = 0 ∧
      Cleared t.scratch (4*a.pitch+1) ∧ t.pc = 0x2a2 := by
  let t := fin291 a s (32*a.pitch)
  have eq := tick291 laws a s _ hv hs.base.val hs.bytes.val hs.size le
  have ok : t.ok = true := by
    change (s.ok && (inFrame a s 0x50 && (s.stack (48+0x50)).isSome) &&
      (inFrame a s 0x38 && (s.stack (48+0x38)).isSome)) = true
    simp only [hs.ok,inFrame,hs.sp,hs.bp,beq_self_eq_true,show s.stack (48+0x50) = _ from hs.base,
      show s.stack (48+0x38) = _ from hs.bytes]; rfl
  have mem : t.scratch = writeBytes (8*(4*a.pitch)) 0 8 s.scratch := by
    have mx : t.scratch = (post291 a s (32*a.pitch)).scratch := after291_scratch a _
    have zx : (s291 a s).r .rax = 0 := rfl
    have same : (s291 a s).scratch = s.scratch := rfl
    rw [mx,post291]; dsimp only; rw [zx,same,show 8*(4*a.pitch) = 32*a.pitch by omega]
  have size : t.scratch.size = a.space := by rw [mem,laws.size,hs.size]
  refine ⟨t,stepGap hs.toTables pos rfl eq ok,{hs.toTables with ok,size},hs.ptr,rfl,?_,rfl⟩
  rw [mem]; exact cleared_succ laws hs.init (by rw [hs.size];omega)

private theorem begin_mark (laws : MemoryRules) {a : Call} {s : Cpu} (hv : a.valid = true)
    (hs : Clear a s (4*a.pitch)) (pos : s.pc = 0x288) (le : 32*a.pitch+a.padding ≤ a.space) :
    ∃ t, Gap a 2 s t ∧ Tables a t ∧ t.r .rbx = a.xptr ∧ t.r .r8 = 0 ∧
      Cleared t.scratch (4*a.pitch+a.padding/8) ∧ t.pc = guardPC a := by
  let z := j288 s (if a.m ≤ 30 then 0x291 else 0x337)
  have ok : z.ok = true := by change (s.ok && true) = true; rw [hs.ok]; rfl
  have hz : Clear a z (4*a.pitch) := {hs with ok := ok}
  have eq : tick a 0x288 s = z := by
    rw [tick288_eq,show (c288 s).flags.getD X86Flags.zero = flagsOfTest (s.r .r10) from rfl,hs.mode]
    by_cases h : a.m ≤ 30 <;> simp only [z,h,↓reduceIte] <;> rfl
  have g := stepGap hs.toTables pos rfl eq ok
  have pc : z.pc = (if a.m ≤ 30 then 0x291 else 0x337) := rfl
  by_cases h : a.m ≤ 30
  · simp only [guardPC,Call.padding,h,↓reduceIte] at le pc ⊢
    obtain ⟨t,hg,ht,bx,it,ready,pt⟩ := padding_step laws hv hz pc le
    exact ⟨t,g.cat hg,ht,bx,it,ready,pt⟩
  · simp only [guardPC,Call.padding,h,↓reduceIte] at pc ⊢
    exact ⟨_,g.cat (stepGap hz.toTables pc rfl (tick337_eq a z) ok),{hz.toTables with},hz.ptr,rfl,hz.init,rfl⟩

theorem buildTables (laws : MemoryRules) {a : Call} {s : Cpu} {seen : Nat → Buf → Prop}
    (hv : a.valid = true) (hm : 4 ≤ a.m) (hs : Start a s) (rules : ProfileRules a seen) :
    ∃ t, Gap a (128*(a.m+1)) s t ∧ Tables a t ∧ Lookup a t.scratch ∧ t.pc = 0x3d0 := by
  obtain ⟨t,g,ht,_,pc,bx,it,lim,mode⟩ := profile_init laws hv hm hs
  have init : Clear a t 0 := ⟨ht,bx,it,lim,mode,by intro j h;omega⟩
  obtain ⟨u,f,hu,pu⟩ := clear_loop laws hv rules.limit (4*a.pitch) (by omega) init pc
  obtain ⟨z,h,hz,ptr,cnt,ready,pz⟩ := begin_mark laws hv hu pu rules.limit
  obtain ⟨v,path,tab,lk,pv⟩ := mark_loop laws hv rules a.m (i := 0) (by omega) hz pz ptr cnt (rules.start _ hz.size ready)
  refine ⟨v,(((g.cat f).cat h).cat path).mono ?_,tab,lk,pv⟩
  have le := rules.limit
  unfold Call.space at le
  omega

end NobleByteLev.Blocks.Native
