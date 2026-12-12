import NobleProtocolExecution

/-! Pure kernel checks for the fixed-stack transform calls. Checkpoints bound
reduction cost; a successful segment preserves every memory byte and composes
with any continuation and accumulated trace. A changed store or register,
invalid fetch, range fault, or early RET fails the check. -/
namespace NobleProtocolExecution.Checkpoints
open NobleProtocolSuccess (sealWritable)
open NobleMemSem (Mem MemRange)
open NobleNttAvx2SimdByteProof (NttState stepInst evalMemAddr decodeNttAvx2Prefix)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open NobleNttAvx2SimdByteProof (NttAvx2Inst lo32)
open X86_64RegAllocSuperoptSem (readYmm256)
open NobleMemSem (readU8Bv)
private def storeSame (s : NttState) : NttAvx2Inst → Bool
  | .storeU16 a r =>
    let d := evalMemAddr s.regs a
    let v := (s.regs r).extractLsb' 0 16
    readU8Bv s.mem d == v.extractLsb' 0 8 && readU8Bv s.mem (d+1#64) == v.extractLsb' 8 8
  | .storeU32 a r =>
    let d := evalMemAddr s.regs a
    let v := lo32 (s.regs r)
    readU8Bv s.mem d == v.extractLsb' 0 8 && readU8Bv s.mem (d+1#64) == v.extractLsb' 8 8 &&
    readU8Bv s.mem (d+2#64) == v.extractLsb' 16 8 && readU8Bv s.mem (d+3#64) == v.extractLsb' 24 8
  | .vmovdquStore a r => s.ymms r == readYmm256 s.mem (evalMemAddr s.regs a)
  | _ => true

open NobleMemSem (writeU8Bv writeU16 writeU32)
open X86_64RegAllocSuperoptSem (writeYmm256 getByte_readYmm256 writeYmm256_readByte writeYmm256_outside)

private theorem put_same {m : Mem} {a v} (h : readU8Bv m a = v) : writeU8Bv m a v = m := by
  subst v
  funext p
  by_cases hp : p = a
  · subst p; simp
  · simp [hp]

private theorem put_ymm (m : Mem) (a : BitVec 64) :
    writeYmm256 m a (readYmm256 m a) = m := by
  funext p
  by_cases h : ∃ k, k < 32 ∧ p = a + BitVec.ofNat 64 k
  · obtain ⟨k, hk, rfl⟩ := h
    rw [writeYmm256_readByte _ _ _ _ hk, getByte_readYmm256 _ _ _ hk]
    rfl
  · exact writeYmm256_outside _ _ _ _ fun k hk hp => h ⟨k, hk, hp⟩

private theorem store_same_sound {rr wr pc inst s t}
    (ok : storeSame s inst = true) (run : stepInst rr wr pc inst s = some (.inl t)) :
    s.mem = t.mem := by
  cases inst with
  | vmovdquStore addr src =>
    simp only [stepInst] at run
    split at run <;> cases run
    simp only [storeSame, beq_iff_eq] at ok
    dsimp only
    rw [ok, put_ymm]
  | storeU16 addr src =>
    simp only [stepInst] at run
    split at run <;> cases run
    simp only [storeSame, Bool.and_eq_true, beq_iff_eq] at ok
    dsimp only [writeU16]
    rw [put_same ok.1, put_same ok.2]
  | storeU32 addr src =>
    simp only [stepInst] at run
    split at run <;> cases run
    simp only [storeSame, Bool.and_eq_true, beq_iff_eq] at ok
    dsimp only [writeU32]
    rw [put_same ok.1.1.1, put_same ok.1.1.2, put_same ok.1.2, put_same ok.2]
  | vmovdquLoad wide dst addr =>
    simp only [stepInst] at run
    by_cases ok : NobleMemSem.inAnyRangeSpanB (evalMemAddr s.regs addr)
        (if wide then 32 else 16) rr = true <;> simp only [ok] at run <;> cases run
    rfl
  | _ =>
    simp only [stepInst] at run
    repeat split at run
    all_goals cases run
    all_goals rfl

open X86_64RegAllocSem (RegFile)
open X86_64RegAllocSuperoptSem (YmmFile)
private def sameRegs (a b : RegFile) : Bool :=
  a .rax == b .rax &&
  a .rcx == b .rcx &&
  a .rdx == b .rdx &&
  a .rbx == b .rbx &&
  a .rsp == b .rsp &&
  a .rbp == b .rbp &&
  a .rsi == b .rsi &&
  a .rdi == b .rdi &&
  a .r8 == b .r8 &&
  a .r9 == b .r9 &&
  a .r10 == b .r10 &&
  a .r11 == b .r11 &&
  a .r12 == b .r12 &&
  a .r13 == b .r13 &&
  a .r14 == b .r14 &&
  a .r15 == b .r15

private theorem sameRegs_sound {a b : RegFile} (h : sameRegs a b = true) : a = b := by
  simp only [sameRegs, Bool.and_eq_true, beq_iff_eq] at h
  funext r
  cases r <;> simp_all only

private def sameYmm (a b : YmmFile) : Bool :=
  a .ymm0 == b .ymm0 &&
  a .ymm1 == b .ymm1 &&
  a .ymm2 == b .ymm2 &&
  a .ymm3 == b .ymm3 &&
  a .ymm4 == b .ymm4 &&
  a .ymm5 == b .ymm5 &&
  a .ymm6 == b .ymm6 &&
  a .ymm7 == b .ymm7 &&
  a .ymm8 == b .ymm8 &&
  a .ymm9 == b .ymm9 &&
  a .ymm10 == b .ymm10 &&
  a .ymm11 == b .ymm11 &&
  a .ymm12 == b .ymm12 &&
  a .ymm13 == b .ymm13 &&
  a .ymm14 == b .ymm14 &&
  a .ymm15 == b .ymm15

private theorem sameYmm_sound {a b : YmmFile} (h : sameYmm a b = true) : a = b := by
  simp only [sameYmm, Bool.and_eq_true, beq_iff_eq] at h
  funext r
  cases r <;> simp_all only

def sameState (s t : NttState) : Bool :=
  s.pc == t.pc && s.flags.zf == t.flags.zf && s.flags.sf == t.flags.sf &&
  s.flags.of_ == t.flags.of_ && s.flags.cf == t.flags.cf &&
  sameRegs s.regs t.regs && sameYmm s.ymms t.ymms

theorem sameState_sound {s t : NttState} (h : sameState s t = true) (mem : s.mem = t.mem) :
    s = t := by
  obtain ⟨_, _, ⟨_, _, _, _⟩, _, _⟩ := s
  obtain ⟨_, _, ⟨_, _, _, _⟩, _, _⟩ := t
  simp only [sameState, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨pc, zf⟩, sf⟩, ofl⟩, cf⟩, r⟩, y⟩ := h
  cases sameRegs_sound r; cases sameYmm_sound y
  cases mem; cases pc; cases zf; cases sf; cases ofl; cases cf
  rfl

def snap (m : Mem) (pc r y : Nat) (zf cf sf ofl : Bool) : NttState where
  regs := fun g => BitVec.ofNat 64 (r >>> (64 * g.enc.toNat))
  ymms := fun v => BitVec.ofNat 256 (y >>> (256 * v.enc.toNat))
  mem := m
  flags := {zf, cf, sf, of_ := ofl}
  pc := pc

private def advance (rr wr : List MemRange) (code : List UInt8) (rsp : BitVec 64) :
    Nat → NttState → List UInt8 → Option NttState
  | 0, s, _ => some s
  | n+1, s, bs => do
    guard (s.regs .rsp == rsp)
    let (i, len) ← decodeNttAvx2Prefix bs
    guard (storeSame s i)
    let .inl t ← stepInst rr wr (s.pc + len) i s | none
    let cs := if s.pc ≤ t.pc then bs.drop (t.pc - s.pc) else code.drop t.pc
    advance rr wr code rsp n {t with mem := s.mem} cs

def linkB (rr wr : List MemRange) (code : List UInt8) (rsp : BitVec 64)
    (n : Nat) (a b : NttState) : Bool :=
  match advance rr wr code rsp n a (code.drop a.pc) with
  | none => false
  | some t => sameState t b

open NobleNttAvx2SimdByteProof (stepNtt decodeNttAvx2At)
private theorem advance_sound {code cs : List UInt8} {s t : NttState} {rr wr : List MemRange}
    {rsp : BitVec 64} {n} (h : cs = code.drop s.pc)
    (run : advance rr wr code rsp n s cs = some t) :
    t.mem = s.mem ∧ ∀ bound k rev, ∃ rev',
      vectorRun (stepNtt rr wr code) (nttEvents code) NttState.regs rsp bound (k + n) s 0 rev =
      vectorRun (stepNtt rr wr code) (nttEvents code) NttState.regs rsp bound k t 0 rev' := by
  induction n generalizing s cs with
  | zero => cases run; exact ⟨rfl, fun _ _ r => ⟨r, rfl⟩⟩
  | succ n ih =>
    rw [advance] at run
    cases hr : (s.regs .rsp == rsp) with
    | false => rw [hr] at run; contradiction
    | true =>
      rw [hr] at run
      cases hd : decodeNttAvx2Prefix cs with
      | none => rw [hd] at run; contradiction
      | some pair =>
        obtain ⟨i, len⟩ := pair
        rw [hd] at run
        simp only [Option.bind_eq_bind, Option.bind_some] at run
        cases same : storeSame s i with
        | false => rw [same] at run; contradiction
        | true =>
          rw [same] at run
          cases he : stepInst rr wr (s.pc + len) i s with
          | none => rw [he] at run; contradiction
          | some o =>
            rw [he] at run
            cases o with
            | inr last => contradiction
            | inl u =>
              let next := if s.pc ≤ u.pc then cs.drop (u.pc - s.pc) else code.drop u.pc
              have drop : next = code.drop ({u with mem := s.mem} : NttState).pc := by
                dsimp only [next]; split
                · rename_i le; rw [h, List.drop_drop, Nat.add_sub_of_le le]
                · rfl
              obtain ⟨e, ext⟩ := ih drop run
              refine ⟨e, fun bound k rev => ?_⟩
              rw [Nat.add_succ, vectorRun]
              unfold stepNtt nttEvents decodeNttAvx2At
              rw [← h, hd, beq_iff_eq.mp hr, BitVec.sub_self]
              have eq : { u with mem := s.mem } = u := by rw [store_same_sound same he]
              simp only [BitVec.toNat_zero, Nat.zero_le, decide_true, he, Option.bind_eq_bind,
                Option.bind_some, Option.pure_def]
              rw [eq] at ext
              exact ext bound k _

/-- Checkpoints are untrusted. The two endpoints agree on memory by construction;
  the checker validates every intervening store as well as all architectural state. -/
def Segment (code : List UInt8) (n : Nat) (a b : NttState) : Prop :=
  ∀ k rev, ∃ rev',
    vectorRun (stepNtt NobleProtocolSuccess.sealInit.readable sealWritable code) (nttEvents code)
      NttState.regs 0x7ffa8#64 8 (k+n) a 0 rev =
    vectorRun (stepNtt NobleProtocolSuccess.sealInit.readable sealWritable code) (nttEvents code)
      NttState.regs 0x7ffa8#64 8 k b 0 rev'

theorem link {code n} {a b : NttState} (mem : a.mem = b.mem)
    (ok : linkB NobleProtocolSuccess.sealInit.readable sealWritable code 0x7ffa8#64 n a b = true) :
    Segment code n a b := by
  unfold linkB at ok
  split at ok
  · contradiction
  · rename_i t run
    obtain ⟨h, ext⟩ := advance_sound rfl run
    rw [← sameState_sound ok (h.trans mem)]
    exact ext 8

theorem Segment.join {code n m a b c} (p : Segment code n a b) (q : Segment code m b c) :
    Segment code (m+n) a c := by
  intro k rev
  obtain ⟨r, e⟩ := p (k+m) rev
  obtain ⟨t, f⟩ := q k r
  exact ⟨t, by rw [← Nat.add_assoc]; exact e.trans f⟩

end NobleProtocolExecution.Checkpoints
