import NobleBlocksCuts

/-!
# Blocks kernel: long-row seed and precomputation (0x79d through 0x7e7)

Symbolic execution of the `m > 128` entry path: the first row buffer is cleared
to the first-row digits, the unrolled-loop constants are computed, and the
machine arrives at `Outer a t 0 (seed a.x)`.  Every transition below is the
real `tick`/`advance` fold; the two scratch stores are rewritten with
`MemoryRules.store`.  No sample input and no table contents are assumed.
-/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1100000

namespace NobleByteLev.Blocks.Native

open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)

/-! ## Machine-local shorthands -/

private def put' (s : Cpu) (r : Gpr) (v : W) : Cpu := {s with r := updateReg s.r r v}
private def reqB' (s : Cpu) (b : Bool) : Cpu := {s with ok := s.ok && b}
private def arith' (s : Cpu) (r : Gpr) (v : W) : Cpu := {put' s r v with flags := none}
private def slotLoad (a : Call) (s : Cpu) (d : Nat) (r : Gpr) : Cpu :=
  put' (reqB' s (inFrame a s d && (s.stack (48+d)).isSome)) r (s.slot d)
private def putScratch (s : Cpu) (i : Nat) (v : W) : Cpu :=
  {s with scratch := writeBytes i v 8 s.scratch}
private def shrink (s : Cpu) (pc : Nat) : Cpu := if s.pc ≤ pc then compact s else s

/-! ## Arithmetic on the immediate encoding -/

private theorem w_add (x y : Nat) : w x + w y = w (x + y) :=
  (BitVec.ofNat_add x y).symm

private theorem w_shl3 (k : Nat) : (w k) <<< (3 % 64) = w (8 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : 3 % 64 = 3 := rfl
  rw [h1]
  omega

private theorem w_shl4 (k : Nat) : (w k) <<< (4 % 64) = w (16 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : 4 % 64 = 4 := rfl
  rw [h1]
  omega

private theorem w_shl4' (k : Nat) : (w k) <<< (UInt8.toNat 4 % 64) = w (16 * k) := by
  rw [show (UInt8.toNat 4 % 64) = (4 % 64) from rfl]
  exact w_shl4 k

private theorem w_shr1 (k : Nat) (h : k < 2^64) : (w k) >>> (1 % 64) = w (k / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have h1 : 1 % 64 = 1 := rfl
  rw [h1]
  change k % 2^64 / 2 = k / 2 % 2^64
  have hk : k % 2^64 = k := Nat.mod_eq_of_lt h
  rw [hk]
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self k 2) h)).symm

private theorem w_and (x y : Nat) : w x &&& w y = w (x &&& y) :=
  (BitVec.ofNat_and).symm

private theorem w_and_one (k : Nat) : w k &&& (1 : W) = w (k % 2) := by
  rw [show (1 : W) = w 1 from rfl, w_and, Nat.and_one_is_mod]

private theorem w_sub (x y : Nat) (hy : y ≤ x) (hx : x < 2^64) :
    w x - w y = w (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  simp only [w, BitVec.toNat_ofNat]
  have hx' : x % 2^64 = x := Nat.mod_eq_of_lt hx
  have hy' : y % 2^64 = y := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hy hx)
  rw [hx', hy']
  have h : 2^64 - y + x = 2^64 + (x - y) := by omega
  rw [h, Nat.add_mod_left, Nat.mod_eq_of_lt]
  omega

/-! ## Fragment 0x79d: base, table end and pair-buffer pointer -/

private def frag79d (a : Call) (s : Cpu) : Cpu :=
  let s0 := {s with pc := 0x7bd}
  let s1 := slotLoad a s0 0x50 .rax
  let s2 := slotLoad a s1 0x38 .rcx
  let s3 := arith' s2 .rax (s2.r .rax + s2.r .rcx)
  let s4 := put' s3 .r9 (s3.r .rax)
  let s5 := slotLoad a s4 0xd0 .r8
  let s6 := arith' s5 .r8 ((s5.r .r8) <<< (4 % 64))
  let s7 := put' s6 .rdi (s6.r .r9 + s6.r .r8)
  arith' s7 .r10 0

private theorem tick79d (a : Call) (s : Cpu) : tick a 0x79d s = frag79d a s := by rfl

private theorem tables79d (a : Call) (s : Cpu) (h : Tables a s) : Tables a (frag79d a s) := by
  have ok : (frag79d a s).ok = true := by
    change (s.ok && (inFrame a s 0x50 && (s.stack (48+0x50)).isSome) &&
      (inFrame a s 0x38 && (s.stack (48+0x38)).isSome) &&
      (inFrame a s 0xd0 && (s.stack (48+0xd0)).isSome)) = true
    simp only [inFrame,h.ok,h.sp,h.bp,beq_self_eq_true,show s.stack (48+0x50) = _ from h.base,
      show s.stack (48+0x38) = _ from h.bytes,show s.stack (48+0xd0) = _ from h.count]
    rfl
  exact {h with ok := ok}

private def cmp7bd (a : Call) (s : Cpu) : Cpu :=
  let s0 := {s with pc := 0x7c9}
  let s1 := slotLoad a s0 0xd0 .rcx
  let s2 := {s1 with flags := some (flagsOfSub (s1.r .r10) (s1.r .rcx))}
  let t := reqB' s2 true
  if evalCond .uge (flagsOfSub (s1.r .r10) (s1.r .rcx)) then {t with pc := 0x7e7} else t

private theorem tick7bd (a : Call) (s : Cpu) : tick a 0x7bd s = shrink (cmp7bd a s) 0x7bd := by rfl

private def cmp7bdState (a : Call) (s : Cpu) : Cpu :=
  let s0 := {s with pc := 0x7c9}
  let s1 := slotLoad a s0 0xd0 .rcx
  let s2 := {s1 with flags := some (flagsOfSub (s1.r .r10) (s1.r .rcx))}
  reqB' s2 true

private def cmp7bdTaken (a : Call) (s : Cpu) : Cpu :=
  let s0 := {s with pc := 0x7c9}
  let s1 := slotLoad a s0 0xd0 .rcx
  let s2 := {s1 with flags := some (flagsOfSub (s1.r .r10) (s1.r .rcx))}
  {reqB' s2 true with pc := 0x7e7}

/-! ## Fragment 0x7c9: two seed-pair stores and the backedge -/

private def frag7c9 (a : Call) (s : Cpu) : Cpu :=
  let s0 := {s with pc := 0x7e7}
  let s1 := step a s0 (.reg (.movRR .r8 .r10))
  let s2 := step a s1 (.reg (.shiftImm8 .shl .r8 4))
  let s3 := step a s2 (.reg (.xorSelf32 .rax))
  let s4 := step a s3 (.store false ⟨.r9, some .r8, 0⟩ .rax)
  let s5 := step a s4 (.reg (.movImm32S .rax 0xffffffff#32))
  let s6 := step a s5 (.store false ⟨.r9, some .r8, 8⟩ .rax)
  let s7 := step a s6 (.reg (.incReg .r10))
  let s8 := step a s7 (.reg (.jmpRel32 0xffffffd6#32))
  if s8.pc ≤ 0x7c9 then compact s8 else s8

private theorem tick7c9 (a : Call) (s : Cpu) : tick a 0x7c9 s = frag7c9 a s := by rfl

/-! ## Fragment 0x7e7: unroll constants, buffer pointers and counters -/

private def codeA : Code := ⟨0x7e7, 0x870, [
  .load false .r8 ⟨.rbp, none, 0xffffffffffffff30⟩,
  .reg (.aluRI8 .sub .r8 0x02#8),
  .reg (.movRR .rax .r8),
  .reg (.shiftImm8 .shr .rax 1),
  .store false ⟨.rbp, none, 0xffffffffffffff38⟩ .rax,
  .reg (.movRR .rax .r8),
  .reg (.aluRI8 .band .rax 0x01#8),
  .store false ⟨.rbp, none, 0xffffffffffffff40⟩ .rax,
  .load false .rax ⟨.rbp, none, 0xffffffffffffff58⟩,
  .reg (.shiftImm8 .shl .rax 3),
  .store false ⟨.rbp, none, 0xffffffffffffff90⟩ .rax]⟩

private def codeB : Code := ⟨0x7e7, 0x870, [
  .load false .rax ⟨.rbp, none, 0xffffffffffffff58⟩,
  .reg (.shiftImm8 .shl .rax 4),
  .store false ⟨.rbp, none, 0xffffffffffffffa0⟩ .rax,
  .load false .rax ⟨.rbp, none, 0xffffffffffffff90⟩,
  .reg (.aluRI8 .sub .rax 0x08#8),
  .store false ⟨.rbp, none, 0xffffffffffffff70⟩ .rax,
  .load false .rax ⟨.rbp, none, 0xffffffffffffffa0⟩,
  .reg (.aluRI8 .sub .rax 0x10#8),
  .store false ⟨.rbp, none, 0xffffffffffffff78⟩ .rax,
  .load false .rax ⟨.rbp, none, 0xffffffffffffffa0⟩,
  .reg (.aluRI8 .sub .rax 0x08#8),
  .store false ⟨.rbp, none, 0xffffffffffffff80⟩ .rax]⟩

private def codeC : Code := ⟨0x7e7, 0x870, [
  .reg (.movRR .r10 .r9),
  .reg (.movRR .r11 .rdi),
  .reg (.xorSelf32 .rax),
  .store false ⟨.rbp, none, 0xffffffffffffffe8⟩ .rax,
  .reg (.xorSelf32 .rax),
  .store false ⟨.rbp, none, 0xfffffffffffffff0⟩ .rax,
  .reg (.xorSelf32 .rax),
  .store false ⟨.rbp, none, 0xffffffffffffff60⟩ .rax]⟩

private def fragA (a : Call) (s : Cpu) : Cpu :=
  let s0 := {s with pc := 0x870}
  let s1 := step a s0 (.load false .r8 ⟨.rbp, none, 0xffffffffffffff30⟩)
  let s2 := step a s1 (.reg (.aluRI8 .sub .r8 0x02#8))
  let s3 := step a s2 (.reg (.movRR .rax .r8))
  let s4 := step a s3 (.reg (.shiftImm8 .shr .rax 1))
  let s5 := step a s4 (.store false ⟨.rbp, none, 0xffffffffffffff38⟩ .rax)
  let s6 := step a s5 (.reg (.movRR .rax .r8))
  let s7 := step a s6 (.reg (.aluRI8 .band .rax 0x01#8))
  let s8 := step a s7 (.store false ⟨.rbp, none, 0xffffffffffffff40⟩ .rax)
  let s9 := step a s8 (.load false .rax ⟨.rbp, none, 0xffffffffffffff58⟩)
  let s10 := step a s9 (.reg (.shiftImm8 .shl .rax 3))
  step a s10 (.store false ⟨.rbp, none, 0xffffffffffffff90⟩ .rax)

private def fragB (a : Call) (s : Cpu) : Cpu :=
  let s0 := {s with pc := 0x870}
  let s1 := step a s0 (.load false .rax ⟨.rbp, none, 0xffffffffffffff58⟩)
  let s2 := step a s1 (.reg (.shiftImm8 .shl .rax 4))
  let s3 := step a s2 (.store false ⟨.rbp, none, 0xffffffffffffffa0⟩ .rax)
  let s4 := step a s3 (.load false .rax ⟨.rbp, none, 0xffffffffffffff90⟩)
  let s5 := step a s4 (.reg (.aluRI8 .sub .rax 0x08#8))
  let s6 := step a s5 (.store false ⟨.rbp, none, 0xffffffffffffff70⟩ .rax)
  let s7 := step a s6 (.load false .rax ⟨.rbp, none, 0xffffffffffffffa0⟩)
  let s8 := step a s7 (.reg (.aluRI8 .sub .rax 0x10#8))
  let s9 := step a s8 (.store false ⟨.rbp, none, 0xffffffffffffff78⟩ .rax)
  let s10 := step a s9 (.load false .rax ⟨.rbp, none, 0xffffffffffffffa0⟩)
  let s11 := step a s10 (.reg (.aluRI8 .sub .rax 0x08#8))
  step a s11 (.store false ⟨.rbp, none, 0xffffffffffffff80⟩ .rax)

private def fragC (a : Call) (s : Cpu) : Cpu :=
  let s0 := {s with pc := 0x870}
  let s1 := step a s0 (.reg (.movRR .r10 .r9))
  let s2 := step a s1 (.reg (.movRR .r11 .rdi))
  let s3 := step a s2 (.reg (.xorSelf32 .rax))
  let s4 := step a s3 (.store false ⟨.rbp, none, 0xffffffffffffffe8⟩ .rax)
  let s5 := step a s4 (.reg (.xorSelf32 .rax))
  let s6 := step a s5 (.store false ⟨.rbp, none, 0xfffffffffffffff0⟩ .rax)
  let s7 := step a s6 (.reg (.xorSelf32 .rax))
  step a s7 (.store false ⟨.rbp, none, 0xffffffffffffff60⟩ .rax)

private theorem tickA (a : Call) (s : Cpu) : evalCode a codeA s = fragA a s := by rfl
private theorem tickB (a : Call) (s : Cpu) : evalCode a codeB s = fragB a s := by rfl
private theorem tickC (a : Call) (s : Cpu) : evalCode a codeC s = fragC a s := by rfl

private def codeFull : Code := ⟨0x7e7, 0x870, codeA.ops ++ (codeB.ops ++ codeC.ops)⟩

private theorem atPCfull : atPC 0x7e7 = some codeFull := by rfl

private theorem evalCode7e7 (a : Call) (s : Cpu) :
    evalCode a codeFull s = fragC a (fragB a (fragA a s)) := by
  unfold evalCode codeFull
  rw [List.foldl_append, List.foldl_append]
  change codeC.ops.foldl (step a) (codeB.ops.foldl (step a)
    (codeA.ops.foldl (step a) {s with pc := 0x870})) = fragC a (fragB a (fragA a s))
  rw [show codeA.ops.foldl (step a) {s with pc := 0x870} = fragA a s from tickA a s]
  rw [show codeB.ops.foldl (step a) (fragA a s) = fragB a (fragA a s) from (tickB a (fragA a s)).trans (by rfl)]
  rw [show codeC.ops.foldl (step a) (fragB a (fragA a s)) = fragC a (fragB a (fragA a s)) from (tickC a (fragB a (fragA a s))).trans (by rfl)]

private theorem tick7e7 (a : Call) (s : Cpu) :
    tick a 0x7e7 s = fragC a (fragB a (fragA a s)) := by
  have h : tick a 0x7e7 s = evalCode a codeFull s := by
    unfold tick
    rw [atPCfull]
    change (let t := evalCode a codeFull s;
      if t.pc ≤ 0x7e7 then compact t else t) = evalCode a codeFull s
    simp only [show (evalCode a codeFull s).pc = 0x870 from rfl,
      show ¬ ((0x870 : Nat) ≤ 0x7e7) from by decide, ite_false]
  rw [h]
  exact evalCode7e7 a s

/-! ## The cleared seed buffers -/

private def seedBuf (a : Call) (buf : Buf) : Nat → Buf
  | 0 => buf
  | k+1 => writeBytes (a.tableEnd + 16*k + 8) (BitVec.allOnes 64) 8
             (writeBytes (a.tableEnd + 16*k) 0 8 (seedBuf a buf k))

private theorem seedBuf_size (laws : MemoryRules) (a : Call) (buf : Buf) (k : Nat) :
    (seedBuf a buf k).size = buf.size := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [seedBuf, laws.size, ih]

private theorem seedBuf_lookup (laws : MemoryRules) (a : Call) (hm : 30 < a.m)
    {buf : Buf} (h : Lookup a buf) (k : Nat) : Lookup a (seedBuf a buf k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [seedBuf]
    have h1 : Lookup a (writeBytes (a.tableEnd + 16*k) 0 8 (seedBuf a buf k)) :=
      lookup_write laws a _ ih hm (by unfold Call.tableEnd; omega)
    exact lookup_write laws a _ h1 hm (by unfold Call.tableEnd; omega)

private theorem seedBuf_span (laws : MemoryRules) (a : Call) (buf : Buf)
    (hsize : buf.size = a.space) (hspace : a.tableEnd + a.stride ≤ a.space)
    {j k : Nat} (hj : j < k) (hk : k ≤ a.blocks) :
    Span a (seedBuf a buf k) (a.tableEnd + 16*j) ⟨0, BitVec.allOnes 64⟩ := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hjk : j = k
    · subst j
      simp only [seedBuf]
      refine span_write laws a (seedBuf a buf k) (i := a.tableEnd + 16*k)
        (v := ⟨0, BitVec.allOnes 64⟩) ?_ ?_
      · have hs : a.stride = 16*a.blocks := rfl
        omega
      · rw [seedBuf_size laws, hsize]
    · have hj' : j < k := by omega
      have hk' : k ≤ a.blocks := by omega
      have hspan := ih hj' hk'
      obtain ⟨hin, hlo, hhi⟩ := hspan
      simp only [seedBuf]
      refine ⟨by omega, ?_, ?_⟩
      · rw [laws.preserve (a.tableEnd + 16*k + 8) (BitVec.allOnes 64) 8 _ (a.tableEnd + 16*j) 8 (Or.inr (by omega)),
            laws.preserve (a.tableEnd + 16*k) 0 8 _ (a.tableEnd + 16*j) 8 (Or.inr (by omega))]
        exact hlo
      · rw [laws.preserve (a.tableEnd + 16*k + 8) (BitVec.allOnes 64) 8 _ (a.tableEnd + 16*j + 8) 8 (Or.inr (by omega)),
            laws.preserve (a.tableEnd + 16*k) 0 8 _ (a.tableEnd + 16*j + 8) 8 (Or.inr (by omega))]
        exact hhi

/-! ## Shape of the seed row -/

private theorem splitRow_get (n j : Nat) (x : Bytes) (hn : j < n) (hx : 64*j < x.length) :
    (splitRow n x)[j]? = some ⟨(x.drop (64*j)).take 64, initial⟩ := by
  induction j generalizing n x with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have hne : x.isEmpty = false := by
        cases x with
        | nil => simp at hx
        | cons _ _ => rfl
      simp only [splitRow, hne, Bool.false_eq_true, ite_false]
      rfl
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hne : x.isEmpty = false := by
        cases x with
        | nil => simp at hx
        | cons _ _ => rfl
      simp only [splitRow, hne, Bool.false_eq_true, ite_false]
      rw [List.getElem?_cons_succ]
      have hx' : 64*j < (x.drop 64).length := by
        rw [List.length_drop]; omega
      have hstep : (x.drop 64).drop (64*j) = x.drop (64*(j+1)) := by
        rw [List.drop_drop]
        congr 1
        omega
      rw [ih n (x.drop 64) (by omega) hx', hstep]

private theorem splitRow_length_le (n : Nat) (x : Bytes) : (splitRow n x).length ≤ n := by
  induction n generalizing x with
  | zero => simp [splitRow]
  | succ n ih =>
    rw [splitRow]
    split
    · simp
    · have := ih (x.drop 64)
      simp only [List.length_cons]
      omega

private theorem seed_blocks_eq (laws : MemoryRules) (a : Call) (hv : a.valid = true)
    (hm : 1 ≤ a.m) : (a.x.length + 63) / 64 = a.blocks := by
  have hlen := (laws.extent hv).1
  rw [hlen]
  unfold Call.blocks
  omega

private theorem seed_get (laws : MemoryRules) (a : Call) (hv : a.valid = true)
    (hm : 129 ≤ a.m) {j : Nat} (hj : j < a.blocks) :
    (seed a.x)[j]? = some ⟨a.column j, initial⟩ := by
  have hlen := (laws.extent hv).1
  have hceil := seed_blocks_eq laws a hv (by omega)
  have hn : j < (a.x.length + 63) / 64 := by omega
  have hx : 64*j < a.x.length := by
    unfold Call.blocks at hj
    omega
  have h := splitRow_get ((a.x.length + 63)/64) j a.x hn hx
  rw [hceil] at h
  rw [seed, hceil]
  simpa [Call.column] using h

private theorem seed_length (laws : MemoryRules) (a : Call) (hv : a.valid = true)
    (hm : 129 ≤ a.m) : (seed a.x).length = a.blocks := by
  have hle : (seed a.x).length ≤ a.blocks := by
    have h := splitRow_length_le ((a.x.length + 63)/64) a.x
    have hc := seed_blocks_eq laws a hv (by omega)
    simp only [seed]
    rw [hc] at h ⊢
    exact h
  have hb : 1 ≤ a.blocks := by unfold Call.blocks; omega
  have hge : a.blocks ≤ (seed a.x).length := by
    have hg := seed_get laws a hv hm (j := a.blocks - 1) (by omega)
    have hlt : a.blocks - 1 < (seed a.x).length := by
      cases Nat.lt_or_ge (a.blocks - 1) (seed a.x).length with
      | inl h => exact h
      | inr h =>
        rw [List.getElem?_eq_none h] at hg
        cases hg
    omega
  omega

/-! ## Compaction facts -/

private theorem compact_scratch (s : Cpu) : (compact s).scratch = s.scratch := rfl
private theorem compact_ok (s : Cpu) : (compact s).ok = s.ok := rfl
private theorem compact_ret (s : Cpu) : (compact s).returned = s.returned := rfl
private theorem compact_regs (s : Cpu) : (compact s).r = s.r :=
  (compact_preserves s 0 (by decide) (by decide)).1

private theorem compact_r (s : Cpu) (r : Gpr) : (compact s).r r = s.r r := by
  rw [compact_regs]

private theorem compact_stack (s : Cpu) (d : Nat) (ha : d % 8 = 0) (hb : d ≤ 272) :
    (compact s).stack d = s.stack d :=
  (compact_preserves s d ha hb).2

private theorem compact_has (s : Cpu) (off : Nat) (v : W) (h : Has s off v)
    (hb : 48+off ≤ 272) (ha : (48+off) % 8 = 0) : Has (compact s) off v := by
  unfold Has at *
  rw [compact_stack s (48+off) ha hb]
  exact h

/-! ## Loop invariant -/

private structure SeedInv (a : Call) (buf0 : Buf) (s : Cpu) (i : Nat) : Prop where
  tables : Tables a s
  pc : s.pc = 0x7bd
  r9 : s.r .r9 = a.base + w a.tableEnd
  rdi : s.r .rdi = a.base + w (a.tableEnd + a.stride)
  iter : s.r .r10 = w i
  scratch : s.scratch = seedBuf a buf0 i

private theorem advance_of_tick (a : Call) (s : Cpu) (pc0 : Nat) (t : Cpu)
    (hp : s.pc = pc0) (ht : tick a pc0 s = t) (hok : s.ok = true)
    (hl : s.returned = none) (tok : t.ok = true) : advance a s = some t := by
  unfold advance
  rw [hp, ht]
  simp [hok, hl, tok, Option.isNone_none]

/-! ## Entry: 0x79d -/

private theorem event79d : event 0x79d = false := by rfl

private theorem entry79d {a : Call} {s : Cpu} (h : Tables a s) (pc : s.pc = 0x79d) :
    ∃ t, Trail a 1 s t [] ∧ SeedInv a s.scratch t 0 := by
  have tab := tables79d a s h
  have src : (frag79d a s).r .r9 = a.base + w a.tableEnd := by
    change s.slot 0x50 + s.slot 0x38 = _
    rw [h.base.val,h.bytes.val]; rfl
  have dst : (frag79d a s).r .rdi = a.base + w (a.tableEnd + a.stride) := by
    change (frag79d a s).r .r9 + (s.slot 0xd0 <<< (4 % 64)) = _
    rw [src,h.count.val,w_shl4,BitVec.add_assoc,w_add]; rfl
  refine ⟨_,.quiet (by rw [pc]; exact event79d) ?_,⟨tab,rfl,src,dst,rfl,rfl⟩⟩
  exact advance_of_tick _ _ _ _ pc (tick79d a s) h.ok h.live tab.ok

/-! ## Step projections at the concrete fragment operands -/

private theorem step_movRR (a : Call) (s : Cpu) (r q : Gpr) :
    step a s (.reg (.movRR r q)) = put' s r (s.r q) := by rfl
private theorem step_xorSelf (a : Call) (s : Cpu) (r : Gpr) :
    step a s (.reg (.xorSelf32 r)) = arith' s r 0 := by rfl
private theorem step_shiftImm (a : Call) (s : Cpu) (op : ShiftOp) (r : Gpr) (n : UInt8) :
    step a s (.reg (.shiftImm8 op r n)) = arith' s r (evalShiftOp op (s.r r) n.toNat) := by rfl
private theorem step_pair0 (a : Call) (s : Cpu) (reg : Gpr) :
    step a s (.store false ⟨.r9, some .r8, 0⟩ reg) =
      storeHeap a s (s.r .r9 + s.r .r8) (s.r reg) false := by rfl

private theorem step_pair8 (a : Call) (s : Cpu) (reg : Gpr) :
    step a s (.store false ⟨.r9, some .r8, 8⟩ reg) =
      storeHeap a s ((s.r .r9 + s.r .r8) + 8) (s.r reg) false := by rfl

private theorem pair_ok (laws : MemoryRules) {a : Call} {s : Cpu} (hv : a.valid = true)
    (reg : Gpr) (i : Nat)
    (h9 : s.r .r9 = a.base + w a.tableEnd) (h8 : s.r .r8 = w (16*i))
    (hsize : s.scratch.size = a.space) (hb : a.tableEnd + 16*i + 8 ≤ a.space) :
    storeHeap a s (s.r .r9 + s.r .r8) (s.r reg) false =
      putScratch s (a.tableEnd + 16*i) (s.r reg) := by
  rw [h9, h8, BitVec.add_assoc, w_add]
  exact laws.store hv s hsize (a.tableEnd + 16*i) (s.r reg) false hb

private theorem pair8_ok (laws : MemoryRules) {a : Call} {s : Cpu} (hv : a.valid = true)
    (reg : Gpr) (i : Nat)
    (h9 : s.r .r9 = a.base + w a.tableEnd) (h8 : s.r .r8 = w (16*i))
    (hsize : s.scratch.size = a.space) (hb : a.tableEnd + 16*i + 16 ≤ a.space) :
    storeHeap a s ((s.r .r9 + s.r .r8) + 8) (s.r reg) false =
      putScratch s (a.tableEnd + 16*i + 8) (s.r reg) := by
  rw [h9, h8, BitVec.add_assoc]
  change storeHeap a s ((a.base + w a.tableEnd) + (w (16*i) + w 8)) (s.r reg) false =
    putScratch s (a.tableEnd + 16*i + 8) (s.r reg)
  rw [w_add, BitVec.add_assoc, w_add]
  rw [show a.tableEnd + (16*i + 8) = a.tableEnd + 16*i + 8 from by omega]
  exact laws.store hv s hsize (a.tableEnd + 16*i + 8) (s.r reg) false hb

private theorem pair0_step (laws : MemoryRules) {a : Call} {s : Cpu} (hv : a.valid = true)
    (reg : Gpr) (i : Nat)
    (h9 : s.r .r9 = a.base + w a.tableEnd) (h8 : s.r .r8 = w (16*i))
    (hsize : s.scratch.size = a.space) (hb : a.tableEnd + 16*i + 8 ≤ a.space) :
    step a s (.store false ⟨.r9, some .r8, 0⟩ reg) =
      putScratch s (a.tableEnd + 16*i) (s.r reg) := by
  rw [step_pair0]
  exact pair_ok laws hv reg i h9 h8 hsize hb

private theorem pair8_step (laws : MemoryRules) {a : Call} {s : Cpu} (hv : a.valid = true)
    (reg : Gpr) (i : Nat)
    (h9 : s.r .r9 = a.base + w a.tableEnd) (h8 : s.r .r8 = w (16*i))
    (hsize : s.scratch.size = a.space) (hb : a.tableEnd + 16*i + 16 ≤ a.space) :
    step a s (.store false ⟨.r9, some .r8, 8⟩ reg) =
      putScratch s (a.tableEnd + 16*i + 8) (s.r reg) := by
  rw [step_pair8]
  exact pair8_ok laws hv reg i h9 h8 hsize hb

private theorem step_movImm32S (a : Call) (s : Cpu) (r : Gpr) (v : BitVec 32) :
    step a s (.reg (.movImm32S r v)) = put' s r (v.signExtend 64) := by rfl

private theorem frag7c9_seed (laws : MemoryRules) {a : Call} {s : Cpu} (hv : a.valid = true)
    (i : Nat) (h9 : s.r .r9 = a.base + w a.tableEnd) (h10 : s.r .r10 = w i)
    (hsize : s.scratch.size = a.space) (hb : a.tableEnd + 16*i + 16 ≤ a.space) :
    frag7c9 a s =
      let s0 := {s with pc := 0x7e7}
      let s1 := step a s0 (.reg (.movRR .r8 .r10))
      let s2 := step a s1 (.reg (.shiftImm8 .shl .r8 4))
      let s3 := step a s2 (.reg (.xorSelf32 .rax))
      let s4 := putScratch s3 (a.tableEnd + 16*i) (s3.r .rax)
      let s5 := step a s4 (.reg (.movImm32S .rax 0xffffffff#32))
      let s6 := putScratch s5 (a.tableEnd + 16*i + 8) (s5.r .rax)
      let s7 := step a s6 (.reg (.incReg .r10))
      let s8 := step a s7 (.reg (.jmpRel32 0xffffffd6#32))
      if s8.pc ≤ 0x7c9 then compact s8 else s8 := by
  unfold frag7c9
  dsimp only
  rw [pair0_step laws hv (reg := .rax) (i := i)
    (by simp +decide only [step_movRR, step_shiftImm, step_xorSelf, put', arith', updateReg,
      h9, ↓reduceIte])
    (by simp +decide only [step_movRR, step_shiftImm, step_xorSelf, put', arith', updateReg,
      h10, evalShiftOp, w_shl4', ↓reduceIte])
    (by simp +decide only [step_movRR, step_shiftImm, step_xorSelf, put', arith', updateReg,
      hsize, ↓reduceIte])
    (by omega)]
  rw [pair8_step laws hv (reg := .rax) (i := i)
    (by simp +decide only [putScratch, step_movRR, step_movImm32S, step_shiftImm, step_xorSelf, put', arith', updateReg,
      ↓reduceIte, h9])
    (by simp +decide only [putScratch, step_movRR, step_movImm32S, step_shiftImm, step_xorSelf, put', arith', updateReg,
      h10, evalShiftOp, w_shl4', ↓reduceIte])
    (by simp only [putScratch, step_movRR, step_movImm32S, step_shiftImm, step_xorSelf, put', arith', updateReg,
      laws.size, hsize])
    hb]

/-! ## The loop test -/

private theorem w_toNat_lt (m n : Nat) (hm : m < 2^64) (hn : n < 2^64) (h : m < n) :
    (w m).toNat < (w n).toNat := by
  simp only [w, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn]
  exact h

private theorem evalCond_uge_false {i blocks : Nat} (hi : i < blocks) (hb : blocks < 2^64) :
    evalCond .uge (flagsOfSub (w i) (w blocks)) = false := by
  have hlt : (w i).toNat < (w blocks).toNat := w_toNat_lt i blocks (by omega) hb hi
  simp only [evalCond, flagsOfSub, hlt, decide_true, Bool.not_true]

private theorem evalCond_uge_true {i blocks : Nat} (hi : i = blocks) :
    evalCond .uge (flagsOfSub (w i) (w blocks)) = true := by
  subst i
  have hlt : ¬(w blocks).toNat < (w blocks).toNat := Nat.lt_irrefl _
  simp only [evalCond, flagsOfSub, hlt, decide_false, Bool.not_false]

private theorem cmp7bd_split (a : Call) (s : Cpu) :
    cmp7bd a s =
      if evalCond .uge (flagsOfSub (s.r .r10) (s.slot 0xd0)) then
        cmp7bdTaken a s else cmp7bdState a s := by rfl

private theorem tick7bd_not (a : Call) (s : Cpu) (i : Nat)
    (h10 : s.r .r10 = w i) (hd0 : s.stack (48+0xd0) = some (w a.blocks))
    (hi : i < a.blocks) (hb : a.blocks < 2^64) :
    tick a 0x7bd s = cmp7bdState a s := by
  have hslot : s.slot 0xd0 = w a.blocks := by
    simp only [Cpu.slot, hd0, Option.getD_some]
  rw [tick7bd, cmp7bd_split, h10, hslot, evalCond_uge_false hi hb]
  rfl

private theorem tick7bd_taken (a : Call) (s : Cpu) (i : Nat)
    (h10 : s.r .r10 = w i) (hd0 : s.stack (48+0xd0) = some (w a.blocks))
    (hi : i = a.blocks) :
    tick a 0x7bd s = cmp7bdTaken a s := by
  have hslot : s.slot 0xd0 = w a.blocks := by
    simp only [Cpu.slot, hd0, Option.getD_some]
  rw [tick7bd, cmp7bd_split, h10, hslot, evalCond_uge_true hi]
  rfl
private theorem frame_compact (a : Call) (s : Cpu) (h : Frame a s) : Frame a (compact s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact compact_ok s ▸ h.ok
  · exact compact_ret s ▸ h.live
  · rw [compact_r]; exact h.sp
  · rw [compact_r]; exact h.bp
  · exact compact_stack s 8 (by decide) (by decide) ▸ h.bx
  · exact compact_stack s 16 (by decide) (by decide) ▸ h.r12
  · exact compact_stack s 24 (by decide) (by decide) ▸ h.r13
  · exact compact_stack s 32 (by decide) (by decide) ▸ h.r14
  · exact compact_stack s 40 (by decide) (by decide) ▸ h.r15
  · exact compact_stack s 48 (by decide) (by decide) ▸ h.rbp
  · rw [compact_scratch]; exact h.size
  · exact compact_has s 0x98 (w a.m) h.m (by decide) (by decide)
  · exact compact_has s 0xb8 (w a.n) h.n (by decide) (by decide)
  · exact compact_has s 0xd8 (w (a.m-1)) h.prev (by decide) (by decide)
  · exact compact_has s 0xa8 (w (a.blocks-1)) h.whole (by decide) (by decide)
  · exact compact_has s 0xd0 (w a.blocks) h.count (by decide) (by decide)
  · exact compact_has s 0x50 a.base h.base (by decide) (by decide)
  · exact compact_has s 0x68 a.yptr h.yptr (by decide) (by decide)

private theorem tables_compact (a : Call) (s : Cpu) (h : Tables a s) : Tables a (compact s) := by
  exact ⟨frame_compact a s h.toFrame,
    compact_has s 0x78 a.base h.dst (by decide) (by decide),
    compact_has s 0x48 (w a.pitch) h.pitch (by decide) (by decide),
    compact_has s 0x38 (w (32*a.pitch)) h.bytes (by decide) (by decide),
    compact_has s 0x58 (a.base + w (16*a.pitch)) h.high (by decide) (by decide)⟩

private theorem tables_cmp (a : Call) (s : Cpu) (h : Tables a s) :
    Tables a (cmp7bdState a s) := by
  have ok : (cmp7bdState a s).ok = true := by
    change (s.ok && (inFrame a s 0xd0 && (s.stack (48+0xd0)).isSome) && true) = true
    simp only [inFrame,h.ok,h.sp,h.bp,beq_self_eq_true,show s.stack (48+0xd0) = _ from h.count]
    rfl
  exact {h with ok := ok}

private theorem w_succ (i : Nat) : w i + 1 = w (i+1) := by
  rw [show (1 : W) = w 1 from rfl, w_add]

private theorem spill70 (a : Call) (s : Cpu) :
    Has (fragA a s) 0x70 (s.slot 0xa8 <<< (3 % 64)) := by rfl

private theorem spillc8 (a : Call) (s : Cpu) :
    Has (fragA a s) 0xc8 ((s.slot 0xd0 - w 2) >>> (1 % 64)) := by rfl

private theorem spillc0 (a : Call) (s : Cpu) :
    Has (fragA a s) 0xc0 ((s.slot 0xd0 - w 2) &&& 1) := by rfl

private theorem spill60 (a : Call) (s : Cpu) :
    Has (fragB a s) 0x60 (s.slot 0xa8 <<< (4 % 64)) := by rfl

private theorem spill80 (a : Call) (s : Cpu) :
    Has (fragB a s) 0x80 ((s.slot 0xa8 <<< (4 % 64)) - w 8) := by rfl

private theorem spill88 (a : Call) (s : Cpu) :
    Has (fragB a s) 0x88 ((s.slot 0xa8 <<< (4 % 64)) - w 16) := by rfl

private theorem spill90 (a : Call) (s : Cpu) :
    Has (fragB a s) 0x90 (s.slot 0x70 - w 8) := by rfl

private theorem spilla0 (a : Call) (s : Cpu) :
    Has (fragC a s) 0xa0 (0) := by rfl

private def frameChecks (a : Call) (s : Cpu) (d : Nat) :=
  inFrame a s d && (s.stack (48+d)).isSome

private theorem readyA (a : Call) (s : Cpu) :
    (fragA a s).ok = (s.ok && frameChecks a s 0xd0 && inFrame a s 0xc8 &&
    inFrame a s 0xc0 && frameChecks a s 0xa8 && inFrame a s 0x70) := by rfl

private theorem readyB (a : Call) (s : Cpu) :
    (fragB a s).ok = (s.ok && frameChecks a s 0xa8 && inFrame a s 0x60 &&
      frameChecks a s 0x70 && inFrame a s 0x90 && (inFrame a s 0x60 && true) &&
      inFrame a s 0x88 && (inFrame a s 0x60 && true) && inFrame a s 0x80) := by rfl

private theorem readyC (a : Call) (s : Cpu) :
    (fragC a s).ok = (s.ok && inFrame a s 0x18 && inFrame a s 0x10 && inFrame a s 0xa0) := by rfl

private theorem rowA {a : Call} {s : Cpu} (h : RowFrame a s) : RowFrame a (fragA a s) := by
  have ok : (fragA a s).ok = true := by
    rw [readyA]
    simp only [h.ok,frameChecks,inFrame,h.sp,h.bp,beq_self_eq_true,
      show s.stack (48+0xd0) = _ from h.count,show s.stack (48+0xa8) = _ from h.whole]
    rfl
  exact {h with ok := ok}

private theorem rowB {a : Call} {s : Cpu} (h : RowFrame a s) {v : W} (last : Has s 0x70 v) :
    RowFrame a (fragB a s) := by
  have ok : (fragB a s).ok = true := by
    rw [readyB]
    simp only [h.ok,frameChecks,inFrame,h.sp,h.bp,beq_self_eq_true,
      show s.stack (48+0x70) = _ from last,show s.stack (48+0xa8) = _ from h.whole]
    rfl
  exact {h with ok := ok}

private theorem rowC {a : Call} {s : Cpu} (h : RowFrame a s) : RowFrame a (fragC a s) := by
  have ok : (fragC a s).ok = true := by
    rw [readyC]
    simp only [h.ok,inFrame,h.sp,h.bp,beq_self_eq_true]
    rfl
  exact {h with ok := ok}

-- Each postcondition is phrased over a fresh CPU. Reducing stack
-- projections through all 31 instructions at once is unnecessary.
private structure StageA (a : Call) (s : Cpu) : Prop extends RowFrame a s where
  pairs : Has s 0xc8 (w ((a.blocks-2)/2))
  single : Has s 0xc0 (w ((a.blocks-2)%2))
  lastM : Has s 0x70 (w (8*(a.blocks-1)))

private structure StageB (a : Call) (s : Cpu) : Prop extends StageA a s where
  lastP : Has s 0x60 (w (16*(a.blocks-1)))
  penM : Has s 0x90 (w (8*(a.blocks-2)))
  penP : Has s 0x88 (w (16*(a.blocks-2)))
  penH : Has s 0x80 (w (16*(a.blocks-2)+8))

private theorem computeA {a : Call} {s : Cpu} (h : RowFrame a s) (min : 3 ≤ a.blocks)
    (max : 16*a.blocks < 2^64) : StageA a (fragA a s) := by
  have mask := spill70 a s
  rw [h.whole.val,w_shl3] at mask
  have pairs := spillc8 a s
  rw [h.count.val,w_sub _ _ (by omega) (by omega),w_shr1 _ (by omega)] at pairs
  have single := spillc0 a s
  rw [h.count.val,w_sub _ _ (by omega) (by omega),w_and_one] at single
  exact ⟨rowA h,pairs,single,mask⟩

private theorem computeB {a : Call} {u : Cpu} (hu : StageA a u) (min : 3 ≤ a.blocks)
    (max : 16*a.blocks < 2^64) : StageB a (fragB a u) := by
  have pv := hu.lastM
  have last := spill60 a u
  rw [hu.whole.val,w_shl4] at last
  have pm := spill90 a u
  rw [pv.val,w_sub _ _ (by omega) (by omega),
    show 8*(a.blocks-1)-8 = 8*(a.blocks-2) by omega] at pm
  have pp := spill88 a u
  rw [hu.whole.val,w_shl4,w_sub _ _ (by omega) (by omega),
    show 16*(a.blocks-1)-16 = 16*(a.blocks-2) by omega] at pp
  have ph := spill80 a u
  rw [hu.whole.val,w_shl4,w_sub _ _ (by omega) (by omega),
    show 16*(a.blocks-1)-8 = 16*(a.blocks-2)+8 by omega] at ph
  exact ⟨⟨rowB hu.toRowFrame pv,hu.pairs,hu.single,pv⟩,last,pm,pp,ph⟩

private theorem computeC {a : Call} {v : Cpu} (h : StageB a v)
    (src : v.r .r9 = a.base + w a.tableEnd) (dst : v.r .rdi = a.base + w (a.tableEnd + a.stride))
    (lk : Lookup a v.scratch) (shape : Shape a (seed a.x))
    (st : Stored a v.scratch a.tableEnd (seed a.x)) : Outer a (fragC a v) 0 (seed a.x) :=
  ⟨rowC h.toRowFrame,rfl,lk,spilla0 a v,h.pairs,h.single,h.lastM,h.lastP,h.penM,h.penP,h.penH,
    shape,a.tableEnd,a.tableEnd+a.stride,Or.inl ⟨rfl,rfl⟩,src,dst,st⟩

private theorem passA (a : Call) (s : Cpu) : (fragA a s).scratch = s.scratch ∧
    (fragA a s).r .r9 = s.r .r9 ∧ (fragA a s).r .rdi = s.r .rdi := ⟨rfl,rfl,rfl⟩

private theorem passB (a : Call) (s : Cpu) : (fragB a s).scratch = s.scratch ∧
    (fragB a s).r .r9 = s.r .r9 ∧ (fragB a s).r .rdi = s.r .rdi := ⟨rfl,rfl,rfl⟩

private theorem precompute {a : Call} {s : Cpu} (h : RowFrame a s) (min : 3 ≤ a.blocks)
    (max : 16*a.blocks < 2^64) (src : s.r .r9 = a.base + w a.tableEnd)
    (dst : s.r .rdi = a.base + w (a.tableEnd + a.stride)) (lk : Lookup a s.scratch)
    (shape : Shape a (seed a.x)) (st : Stored a s.scratch a.tableEnd (seed a.x)) :
    Outer a (fragC a (fragB a (fragA a s))) 0 (seed a.x) := by
  have hu := computeA h min max
  have hv := computeB hu min max
  obtain ⟨u,u9,ud⟩ := passA a s
  obtain ⟨v,v9,vd⟩ := passB a (fragA a s)
  exact computeC hv (v9.trans (u9.trans src)) (vd.trans (ud.trans dst))
    (by rw [v,u]; exact lk) shape (by rw [v,u]; exact st)

/-! ## One pair per loop iteration -/

-- After the stores, only the counter and jump remain. Isolate the
-- backedge so the compacted stack is never unfolded by arithmetic.
private def back (a : Call) (s : Cpu) (i : Nat) : Cpu :=
  let s0 := {s with pc := 0x7e7}
  let s1 := step a s0 (.reg (.movRR .r8 .r10))
  let s2 := step a s1 (.reg (.shiftImm8 .shl .r8 4))
  let s3 := step a s2 (.reg (.xorSelf32 .rax))
  let s4 := putScratch s3 (a.tableEnd + 16*i) (s3.r .rax)
  let s5 := step a s4 (.reg (.movImm32S .rax 0xffffffff#32))
  let s6 := putScratch s5 (a.tableEnd + 16*i + 8) (s5.r .rax)
  let s7 := step a s6 (.reg (.incReg .r10))
  step a s7 (.reg (.jmpRel32 0xffffffd6#32))

private theorem jump_mem (a : Call) (s : Cpu) (hp : s.pc = 0x7e7) :
    (step a s (.reg (.jmpRel32 0xffffffd6#32))).scratch = s.scratch := by
  cases s
  simp only at hp
  subst_vars
  rfl

private theorem inc_mem (a : Call) (s : Cpu) :
    (step a s (.reg (.incReg .r10))).scratch = s.scratch := rfl

private theorem back_mem (a : Call) (s : Cpu) (i : Nat) :
    (back a s i).scratch = writeBytes (a.tableEnd + 16*i + 8) ((0xffffffff#32).signExtend 64) 8
      (writeBytes (a.tableEnd + 16*i) 0 8 s.scratch) := by
  unfold back
  dsimp only
  rw [jump_mem _ _ (by rfl), inc_mem]
  simp only [putScratch,step_movImm32S,step_xorSelf,step_shiftImm,step_movRR,
    arith',put',updateReg,beq_self_eq_true,↓reduceIte]

private theorem back_inv (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {buf : Buf}
    (h : Tables a s) (src : s.r .r9 = a.base + w a.tableEnd)
    (dst : s.r .rdi = a.base + w (a.tableEnd + a.stride)) (cnt : s.r .r10 = w i)
    (mem : s.scratch = seedBuf a buf i) : SeedInv a buf (compact (back a s i)) (i+1) := by
  have sc : (back a s i).scratch = seedBuf a buf (i+1) := by
    rw [back_mem,show ((0xffffffff#32).signExtend 64) = BitVec.allOnes 64 by decide,mem,seedBuf]
  have sz : (back a s i).scratch.size = a.space := by
    rw [sc, seedBuf_size laws, ← seedBuf_size laws a buf i, ← mem, h.size]
  have hb : Tables a (back a s i) := {h with size := sz}
  refine ⟨tables_compact _ _ hb, rfl, ?_, ?_, ?_, (compact_scratch _).trans sc⟩
  · rw [compact_r]; exact src
  · rw [compact_r]; exact dst
  · rw [compact_r]; change s.r .r10 + 1 = w (i+1); rw [cnt,w_succ]

private theorem seed_step (laws : MemoryRules) {a : Call} {s : Cpu} {i : Nat} {buf : Buf}
    (hv : a.valid = true) (hm : 129 ≤ a.m) (hb : a.blocks < 2^64)
    (h : SeedInv a buf s i) (hi : i < a.blocks) :
    ∃ t, Gap a 2 s t ∧ SeedInv a buf t (i+1) := by
  let z := cmp7bdState a s
  have hz : Tables a z := tables_cmp _ _ h.tables
  have g : Gap a 1 s z := .quiet (by rw [h.pc]; rfl)
    (advance_of_tick _ _ _ _ h.pc (tick7bd_not a s i h.iter h.tables.count hi hb)
      h.tables.ok h.tables.live hz.ok)
  have inv : SeedInv a buf (compact (back a z i)) (i+1) :=
    back_inv laws hz h.r9 h.rdi h.iter h.scratch
  have pos : z.pc = 0x7c9 := rfl
  have eq : tick a 0x7c9 z = compact (back a z i) := by
    obtain ⟨_,_,str,_,space,_⟩ := geom a hm
    rw [tick7c9, frag7c9_seed laws hv i (s := z) h.r9 h.iter hz.size (by omega)]
    rfl
  have g' : Gap a 1 z (compact (back a z i)) := .quiet (by rw [pos]; rfl)
    (advance_of_tick _ _ _ _ pos eq hz.ok hz.live inv.tables.ok)
  exact ⟨_,g.cat g',inv⟩

-- The comparator is executed once more at equality. The 7e7 fragment
-- installs both row pointers and the pair/tail counts for the next cut.
private theorem seed_end (laws : MemoryRules) {a : Call} {s : Cpu} {buf : Buf}
    (hv : a.valid = true) (hm : 129 ≤ a.m) (max : 16*a.blocks < 2^64)
    (sz : buf.size = a.space) (lk : Lookup a buf) (h : SeedInv a buf s a.blocks) :
    ∃ t, Gap a 2 s t ∧ Outer a t 0 (seed a.x) := by
  let z := cmp7bdTaken a s
  have same := tables_cmp _ _ h.tables
  have hz : Tables a z := {same with ok := same.ok}
  have g : Gap a 1 s z := .quiet (by rw [h.pc]; rfl)
    (advance_of_tick _ _ _ _ h.pc (tick7bd_taken a s _ h.iter h.tables.count rfl)
      h.tables.ok h.tables.live hz.ok)
  have sc : z.scratch = seedBuf a buf a.blocks := h.scratch
  have lz : Lookup a z.scratch := sc.symm ▸ seedBuf_lookup laws a (by omega) lk a.blocks
  obtain ⟨_,_,_,min,space,_⟩ := geom a hm
  have len := seed_length laws a hv hm
  have digit : ∀ j r, (seed a.x)[j]? = some r → j < a.blocks ∧ r = ⟨a.column j, initial⟩ := by
    intro j r hr
    have lt : j < a.blocks := by
      apply Nat.lt_of_not_ge; intro hge
      rw [List.getElem?_eq_none (by omega)] at hr
      contradiction
    rw [seed_get laws a hv hm lt] at hr
    exact ⟨lt,(Option.some.inj hr).symm⟩
  have shape : Shape a (seed a.x) := by
    refine ⟨len,?_⟩
    intro j r hr
    rw [(digit j r hr).2]
  have store : Stored a z.scratch a.tableEnd (seed a.x) := by
    intro j r hr
    obtain ⟨lt,eq⟩ := digit j r hr
    rw [sc,eq]
    exact seedBuf_span laws a buf sz (by omega) lt (Nat.le_refl _)
  have fin := precompute hz.rowFrame min max h.r9 h.rdi lz shape store
  have pos : z.pc = 0x7e7 := rfl
  have g' : Gap a 1 z (fragC a (fragB a (fragA a z))) := .quiet (by rw [pos]; rfl)
    (advance_of_tick _ _ _ _ pos (tick7e7 _ _) hz.ok hz.live fin.ok)
  exact ⟨_,g.cat g',fin⟩

theorem seedRows (laws : MemoryRules) {a : Call} {s : Cpu} (hv : a.valid = true)
    (hm : 129 ≤ a.m) (h : Tables a s) (lk : Lookup a s.scratch) (pc : s.pc = 0x79d) :
    ∃ t, Gap a (2*a.blocks+3) s t ∧ Outer a t 0 (seed a.x) := by
  have max : 16*a.blocks < 2^64 := by
    obtain ⟨_,_,_,_⟩ := laws.extent hv
    unfold Call.blocks; omega
  have loop : ∀ i, i ≤ a.blocks → ∃ z, Gap a (1+2*i) s z ∧ SeedInv a s.scratch z i := by
    intro i hi
    induction i with
    | zero => exact entry79d h pc
    | succ i ih =>
      obtain ⟨z,path,hz⟩ := ih (by omega)
      obtain ⟨t,g,ht⟩ := seed_step laws hv hm (by omega) hz hi
      exact ⟨t,(path.cat g).mono (by omega),ht⟩
  obtain ⟨z,path,hz⟩ := loop a.blocks (Nat.le_refl _)
  obtain ⟨t,g,ht⟩ := seed_end laws hv hm max h.size lk hz
  exact ⟨t,(path.cat g).mono (by omega),ht⟩

end NobleByteLev.Blocks.Native
