import NobleBlocksSeed
import NobleBlocksInterior

/-! The seed loop establishes the first outer cut. Each iteration consumes
one byte and swaps the two disjoint row buffers. Export the current pointer,
not its successor, once the unsigned counter has reached n. -/
set_option autoImplicit false
namespace NobleByteLev.Blocks.Native
open X86_64ScalarSuperoptSem X86_64RegAllocSem
open Packed (Cell Planes Chunk lane eqMask zero)

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

-- When the row index reaches n, the unsigned condition at 870 exits.
private def testOuter (s : Cpu) (a : Call) (pc : Nat) : Cpu :=
  let i := s.slot 0xa0
  let n := s.slot 0xb8
  {s with
    pc := pc
    r := updateReg (updateReg s.r .rax i) .rcx n
    ok := s.ok && (inFrame a s 0xa0 && (s.stack (48+0xa0)).isSome) &&
      (inFrame a s 0xb8 && (s.stack (48+0xb8)).isSome) && true
    flags := some (flagsOfSub i n)}

private def atEnd (s : Cpu) := evalCond .uge (flagsOfSub (s.slot 0xa0) (s.slot 0xb8))

private theorem test_outer (a : Call) (s : Cpu) :
    tick a 0x870 s =
    let t := if atEnd s then testOuter s a 0xca6 else testOuter s a 0x887
    if t.pc ≤ 0x870 then compact t else t := by rfl

private theorem export_row (a : Call) (s : Cpu) :
    tick a 0xca6 s = {s with
      pc := 0xcaa
      ok := s.ok && inFrame a s 0x78
      stack := fun i => if i == 48+0x78 then some (s.r .r10) else s.stack i} := by rfl

private theorem rows_end {a : Call} {s : Cpu} {rs : List Chunk}
    (hs : Outer a s a.n rs) : ∃ t, Gap a 2 s t ∧ FinalRow a t rs := by
  have stop : atEnd s = true := by simp [atEnd, evalCond, hs.iter.val, hs.n.val, flagsOfSub]
  let z := testOuter s a 0xca6
  have hz : tick a 0x870 s = z := by rw [test_outer,stop]; rfl
  have ok : z.ok = true := by
    simp only [z, testOuter, hs.ok, inFrame, hs.sp, hs.bp, beq_self_eq_true,
      show s.stack (48+0xa0) = _ from hs.iter, show s.stack (48+0xb8) = _ from hs.n]
    rfl
  have ok' : (tick a 0xca6 z).ok = true := by
    have sp : z.r .rsp = a.sp - 272 := hs.sp
    have bp : z.r .rbp = a.sp - 48 := hs.bp
    rw [export_row]
    simp only [ok, inFrame, bp,sp,beq_self_eq_true]
    rfl
  have g : Gap a 1 s z := by
    refine .quiet (by rw [hs.pc]; rfl) ?_
    simp [advance, hs.pc, hz, hs.ok, hs.live, ok]
  have h : Gap a 1 z (tick a 0xca6 z) := by
    have pc : z.pc = 0xca6 := rfl
    have live : z.returned = none := hs.live
    refine .quiet (by rw [pc]; rfl) ?_
    simp [advance,pc,ok,live,ok']
  obtain ⟨p,q,_,src,_,st⟩ := hs.rows
  refine ⟨_,g.cat h,⟨?_,rfl,hs.shape,p,?_,st⟩⟩
  · exact {hs.toFrame with ok := ok'}
  · exact congrArg some src

-- Induct on the unprocessed suffix, not on the machine counters. The
-- list length ties each counter to a real input byte by construction.
private theorem remaining (laws : MemoryRules) {a : Call} (hv : a.valid = true)
    (hm : 129 ≤ a.m) {s : Cpu} {rs : List Chunk} {i : Nat} (hs : Outer a s i rs)
    (ys : Bytes) (suf : a.y.drop i = ys) (len : i + ys.length = a.n) :
    ∃ t vs ts, Trail a (ys.length * (64 * (a.blocks+1)) + 2) s t ts ∧
      Batch ys rs vs ts ∧ FinalRow a t vs := by
  induction ys generalizing s rs i with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at len
    subst i
    obtain ⟨t,gap,fin⟩ := rows_end hs
    rw [List.length_nil,Nat.zero_mul]
    exact ⟨t,rs,[],gap,.nil rs,fin⟩
  | cons b bs ih =>
    have hy : a.y[i]? = some b := by
      have h : (a.y.drop i)[0]? = some b := by rw [suf]; rfl
      rw [List.getElem?_drop] at h
      exact h
    obtain ⟨z,us,ts,path,line,hz⟩ := longLine laws hv hm hs hy
    have rest : a.y.drop (i+1) = bs := by rw [← List.tail_drop, suf]; rfl
    obtain ⟨t,vs,qs,more,batch,fin⟩ := ih hz rest (by simp only [List.length_cons] at len; omega)
    refine ⟨t,vs,ts ++ qs,(path.cat more).mono ?_,.cons line batch,fin⟩
    rw [List.length_cons, Nat.succ_mul bs.length]
    omega

theorem longRows (laws : MemoryRules) {a : Call} {s : Cpu} (hv : a.valid = true)
    (hm : 129 ≤ a.m) (hs : Tables a s) (lk : Lookup a s.scratch) (pc : s.pc = 0x79d) :
    Produced a s := by
  have hn := (laws.extent hv).2.1
  obtain ⟨z,beginPath,hz⟩ := seedRows laws hv hm hs lk pc
  obtain ⟨t,vs,ts,path,batch,fin⟩ := remaining laws hv hm hz a.y (by simp) (by omega)
  refine ⟨t,vs,ts,(beginPath.cat path).mono ?_,batch,fin⟩
  rw [hn, rowBound, Nat.mul_add 128, Nat.add_mul, Nat.mul_one, Nat.mul_assoc 128 a.n,
    Nat.mul_left_comm a.n 64]
  omega

end NobleByteLev.Blocks.Native
