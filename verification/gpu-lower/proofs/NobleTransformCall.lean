import NobleProtocolPath
import NobleNttCheckpoints

namespace NobleProtocolExecution.Checkpoints
open NobleProtocolSuccess (sealWritable sealInit)
open NobleWholeProtocolCryptoByteProof
open NobleNttAvx2SimdByteProof (NttState)
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

open X86_64RegAllocLinkedSem (RALinkedState raDefaultHavoc decodeLinkedAt)
open NobleNttAvx2SimdByteProof (stepNtt decodeNttAvx2At)

private def lastB (code : List UInt8) (s : NttState) : Bool :=
  s.regs .rsp == 0x7ffa8#64 && match decodeNttAvx2At code s.pc with
  | some (.ret, _) => true
  | _ => false

private theorem last_sound {code : List UInt8} {s : NttState} (ok : lastB code s = true)
    (k : Nat) (rev : Trace) : ∃ t tr,
    vectorRun (stepNtt sealInit.readable sealWritable code) (nttEvents code) NttState.regs
      0x7ffa8#64 8 (k+1) s 0 rev = some ((t, 0), tr) ∧
    vectorPost t.regs t.flags t.mem = vectorPost s.regs s.flags s.mem := by
  simp only [lastB, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨rsp, ret⟩ := ok
  split at ret
  · rename_i next dec
    rw [vectorRun]
    unfold stepNtt nttEvents
    rw [rsp, dec]
    exact ⟨{s with pc := next}, _, rfl, rfl⟩
  · contradiction

private theorem segment_return {code n a b} (p : Segment code n a b) (ok : lastB code b = true)
    (le : n < fuelPerCall) : ∃ t tr,
    runNtt sealInit.readable sealWritable code 0x7ffa8#64 8 fuelPerCall a = some ((t, 0), tr) ∧
    vectorPost t.regs t.flags t.mem = vectorPost b.regs b.flags b.mem := by
  let k := fuelPerCall - (n+1)
  obtain ⟨r, e⟩ := p (k+1) []
  obtain ⟨t, tr, f, eq⟩ := last_sound ok k r
  refine ⟨t, tr, ?_, eq⟩
  rw [runNtt_exact, show fuelPerCall = k+1+n from by unfold k; omega, e, f]

open X86_64RegAllocSem (applyRel32 updateReg)
open NobleMemSem (inAnyRangeB)
open X86_64RegAllocLinkedSem (applyCallPostRegs)
open NobleCtLeakageByteSem (instLeakEvents)

def transform (base : Nat) (code : List UInt8) : Child := ⟨base, code, 8, .ntt⟩

def accepts (s : RALinkedState) (base : Nat) (code : List UInt8)
    (a b : NttState) : Bool :=
  let p := vectorPost b.regs b.flags b.mem
  let next := s.pc+5
  let i := childState s
  match decodeLinkedAt image s.pc with
  | some (.callRel32 rel, pc) =>
    !s.halted && pc == next && applyRel32 pc rel == some base &&
    (s.regs .rsp).toNat % 16 == 0 && s.regs .rsp - 8#64 == 0x7ffa8#64 &&
    apart (s.regs .rsp - 8#64) 8 sealInit.readable sealWritable &&
    inAnyRangeB (s.regs .rdi) sealInit.readable && inAnyRangeB (s.regs .rsi) sealInit.readable &&
    sameState i a && lastB code b && p.retPc == BitVec.ofNat 64 next &&
    p.rsp == s.regs .rsp && p.rax == 0#64 && p.rbx == s.regs .rbx && p.rbp == s.regs .rbp &&
    p.r12 == s.regs .r12 && p.r13 == s.regs .r13 && p.r14 == s.regs .r14 && p.r15 == s.regs .r15
  | _ => false

private theorem post_eq (s : RALinkedState) (b : NttState)
    (mem : b.mem = (childState s).mem)
    (rsp : b.regs .rsp + 8#64 = s.regs .rsp) (rax : b.regs .rax = 0#64)
    (rbx : b.regs .rbx = s.regs .rbx) (rbp : b.regs .rbp = s.regs .rbp)
    (r12 : b.regs .r12 = s.regs .r12) (r13 : b.regs .r13 = s.regs .r13)
    (r14 : b.regs .r14 = s.regs .r14) (r15 : b.regs .r15 = s.regs .r15) :
    callPost raDefaultHavoc s (s.pc+5) 8 0 (vectorPost b.regs b.flags b.mem) = afterNTT s := by
  rw [mem]
  unfold afterNTT callPost
  congr 1
  funext r
  cases r <;> first | rfl | exact rax | exact rbx | exact rbp | exact r12 | exact r13 | exact r14 | exact r15 | skip
  change b.regs .rsp + 8#64 = s.regs .rsp - 8#64 + 8#64
  rw [rsp, BitVec.sub_add_cancel]

theorem transform_path {v : Vector} {s base code} {a b : NttState} {n}
    (readable : v.init.readable = sealInit.readable)
    (lookup : children.find? (fun c => c.offset == base) = some (transform base code))
    (layout : X86_64CallLinkSem.hasBytesAt image base code)
    (ma : (childState s).mem = a.mem) (mb : b.mem = (childState s).mem)
    (p : Segment code n a b) (bound : n < fuelPerCall)
    (ok : accepts s base code a b = true) : Path v 1 s (afterNTT s) := by
  unfold accepts at ok
  dsimp only at ok
  split at ok
  · rename_i rel pc dec
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at ok
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨live, rfl⟩, tgt⟩, aligned⟩, rsp⟩, disjoint⟩, di⟩, si⟩, start⟩, last⟩, ret⟩, popped⟩, ax⟩, bx⟩, bp⟩, r12⟩, r13⟩, r14⟩, r15⟩ := ok
    rw [← sameState_sound start ma] at p
    obtain ⟨u, tr, run, post⟩ := segment_return p last bound
    let c := transform base code
    let init := mkCallChildInit s (s.pc+5) sealInit.readable
    let out := vectorPost b.regs b.flags b.mem
    have he : c.run code sealWritable fuelPerCall init = some ((out, 0), tr.map (relocate base)) := by
      change (do
        let ((t, peak), obs) ← runNtt sealInit.readable sealWritable code (s.regs .rsp - 8#64)
          8 fuelPerCall (childState s)
        return ((vectorPost t.regs t.flags t.mem, peak), obs.map (relocate base))) = _
      rw [rsp, run]
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, post, out]
    have eq := post_eq s b mb popped ax bx bp r12 r13 r14 r15
    unfold Path
    rw [readable, ← eq]
    refine ⟨(instLeakEvents (.callRel32 rel) s ++ tr.map (relocate base)) ++ [], fun labels =>
      .step ?_ (.refl _)⟩
    have trace : childTrace sealWritable (c.bind labels) init = tr.map (relocate base) := by
      unfold childTrace
      change (match children.find? (fun d => d.offset == base) with
        | none => []
        | some d => ((d.run code sealWritable fuelPerCall init).map Prod.snd).toList.flatten) = _
      rw [lookup]
      change ((c.run code sealWritable fuelPerCall init).map Prod.snd).toList.flatten = _
      simp [he]
    rw [← trace]
    refine .callRel32 s rel (s.pc+5) base (c.bind labels) fuelPerCall 0 out live dec aligned tgt
      (List.mem_map.mpr ⟨c, List.mem_of_find?_eq_some lookup, rfl⟩) rfl layout
      (apart_sound disjoint) ⟨di, si⟩ ?_
    change (c.run code sealWritable fuelPerCall init).map (fun o => o.1.1) = some out ∧
      (c.run code sealWritable fuelPerCall init).map (fun o => o.1.2) = some 0 ∧ _
    rw [he]
    exact ⟨rfl, rfl, ret, popped⟩
  · contradiction

end NobleProtocolExecution.Checkpoints
