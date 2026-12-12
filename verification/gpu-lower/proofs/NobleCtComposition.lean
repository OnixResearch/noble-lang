import NobleCtCfgEdge
import NobleCtNonCall
import NobleCtCallReturn

/-!
Two-run soundness of the relative CT checker on a *placed* caller. This
is a termination-insensitive theorem, not a progress theorem. The premises
on the environment are local: a private frame, an unambiguous ABI-preserving
callee table and a leakage contract on each reachable call. In particular
`allowCalls = true` is not a proof of that contract. The same verdict bit
is required on both sides only at explicitly declassified branches.
-/
namespace NobleWholeProtocolCryptoByteProof
open NobleMemSem (MemRange)
open X86_64MemSem (MemAbiInitState)
open X86_64RegAllocSem (applyRel32 evalCond)
open X86_64RegAllocLinkedSem (LinkedX86Inst RALinkedState RALinkedCallee RAHavoc
  CalleeInterfaceHolds decodeLinkedAt stepRANonCall)
open NobleCtLeakageByteSem (CtLeakEvent instLeakEvents)

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

abbrev CtInv := List (Nat × CtTaint)

def shiftInv (base : Nat) (inv : CtInv) : CtInv := inv.map fun (pc, t) => (base + pc, t)

private theorem lookup_shift (base pc : Nat) (inv : CtInv) :
    lookupCtInv (shiftInv base inv) (base + pc) = lookupCtInv inv pc := by
  induction inv with
  | nil => rfl
  | cons h tl ih =>
    rcases h with ⟨p, t⟩
    change lookupCtInv ((base+p, t) :: shiftInv base tl) (base + pc) = _
    simp only [lookupCtInv, beq_iff_eq, Nat.add_left_cancel_iff, ih]

private theorem lookup_base {base pc : Nat} {inv : CtInv} {t : CtTaint}
    (h : lookupCtInv (shiftInv base inv) pc = some t) : base ≤ pc := by
  induction inv with
  | nil => contradiction
  | cons pair tl ih =>
    rcases pair with ⟨p, u⟩
    change lookupCtInv ((base+p, u) :: shiftInv base tl) pc = _ at h
    rw [lookupCtInv] at h
    split at h
    · rename_i he; rw [← beq_iff_eq.mp he]; exact Nat.le_add_right _ _
    · exact ih h

private theorem rel_shift (base : Nat) {pc tgt : Nat} {r : BitVec 32}
    (h : applyRel32 pc r = some tgt) : applyRel32 (base + pc) r = some (base + tgt) := by
  simp only [applyRel32] at *
  split at h
  · contradiction
  · cases h; split
    · omega
    · congr 1; omega

private theorem succ_shift {next : Nat} {inst : LinkedX86Inst} {post : CtTaint}
    {inv : CtInv} (base : Nat) (ok : ctSuccOk inv inst next post = true) :
    ctSuccOk (shiftInv base inv) inst (base + next) post = true := by
  cases inst with
  | base b =>
    cases b with
    | jccRel32 cc rel =>
      cases ht : applyRel32 next rel with
      | none => simp [ctSuccOk, ht] at ok
      | some tgt =>
        simpa only [ctSuccOk, ht, rel_shift base ht, lookup_shift] using ok
    | jmpRel32 rel =>
      cases ht : applyRel32 next rel with
      | none => simp [ctSuccOk, ht] at ok
      | some tgt =>
        simpa only [ctSuccOk, ht, rel_shift base ht, lookup_shift] using ok
    | ret => rfl
    | _ => simpa only [ctSuccOk, lookup_shift] using ok
  | _ => simpa only [ctSuccOk, lookup_shift] using ok

private theorem decode_shift {code : List UInt8} {base pc i next}
    (h : decodeLinkedAt (code.drop base) pc = some (i, next)) :
    decodeLinkedAt code (base + pc) = some (i, base + next) := by
  unfold decodeLinkedAt at *
  rw [List.drop_drop] at h
  split at h
  · cases h; simp only [Nat.add_assoc]
  · contradiction

structure CtSite where
  image : List UInt8
  base : Nat
  prog : List LinkedX86Inst
  inv : CtInv
  entry : CtTaint
  verdictPcs : List Nat
  allowCalls : Bool
  children : List RALinkedCallee
  rr : List MemRange
  wr : List MemRange
  childTrace : RALinkedCallee → MemAbiInitState → List CtLeakEvent

abbrev CtSite.atPc (c : CtSite) (pc : Nat) := lookupCtInv (shiftInv c.base c.inv) pc
abbrev CtSite.permit (c : CtSite) (pc : Nat) := c.verdictPcs.contains (pc - c.base)
abbrev CtSite.Step (c : CtSite) (h : RAHavoc) :=
  StepRALinkedCtLogged c.image c.children c.rr c.wr h c.childTrace
abbrev CtSite.Run (c : CtSite) (h : RAHavoc) :=
  ExecRALinkedCtLogged c.image c.children c.rr c.wr h c.childTrace

def CtSite.Checked (c : CtSite) : Prop :=
  checkCtCfg c.prog c.inv c.entry c.verdictPcs c.allowCalls = true ∧
  decodeLinkedProgAt (c.image.drop c.base) 0 c.prog

private theorem CtSite.fetch {c : CtSite} (checked : c.Checked) {pc t}
    (atPC : c.atPc pc = some t) :
    ∃ i n u, decodeLinkedAt c.image pc = some (i, n) ∧
      ctStepInst i t (c.permit pc) c.allowCalls = some u ∧
      ctSuccOk (shiftInv c.base c.inv) i n u = true := by
  have le := lookup_base (base := c.base) (inv := c.inv) atPC
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [CtSite.atPc, lookup_shift] at atPC
  obtain ⟨i, next, post, dec, ts, edges⟩ := ctCfg_fetch checked.1 checked.2 atPC
  exact ⟨i, c.base + next, post, decode_shift dec, by simpa [CtSite.permit] using ts,
    succ_shift c.base edges⟩

private theorem CtSite.start {c : CtSite} (checked : c.Checked) :
    ∃ t, c.atPc c.base = some t ∧ c.entry.le t = true := by
  have good := checked.1
  unfold checkCtCfg at good
  split at good
  · rename_i t tl he
    rw [Bool.and_eq_true] at good
    refine ⟨t, ?_, good.1⟩
    change lookupCtInv _ (c.base + 0) = _
    rw [lookup_shift, he, lookupCtInv]; rfl
  · contradiction

-- Unary safety assertions on the states reachable from a particular entry.
-- A disclosure fixes one observed branch bit, not arbitrary flags or memory.
def CtSite.Valid (c : CtSite) (bit : Bool) (s : RALinkedState) : Prop :=
  ∀ t, c.atPc s.pc = some t → CtSpillPrivate t s c.wr ∧
    (∀ cc rel next, decodeLinkedAt c.image s.pc = some (.base (.jccRel32 cc rel), next) →
      c.permit s.pc = true → evalCond cc s.flags = bit) ∧
    (∀ rel next lc, lc ∈ c.children →
      decodeLinkedAt c.image s.pc = some (.callRel32 rel, next) →
      applyRel32 next rel = some lc.targetOff → CtCallSpillPrivate t lc s c.wr)

def CtSite.Safe (c : CtSite) (bit : Bool) (h : RAHavoc) (s : RALinkedState) : Prop :=
  ∀ {k x trace}, c.Run h k s x trace → x.halted = false → c.Valid bit x

private theorem CtSite.advance {c : CtSite} {bit h a x tr}
    (safe : c.Safe bit h a) (st : c.Step h a x tr) : c.Safe bit h x :=
  fun {_ _ _} tail => safe (.step st tail)

-- Public projection at a call site is exactly the incoming taint, not full
-- memory equality. A child with a differing address or branch cannot satisfy it.
def CtSite.ChildrenCT (c : CtSite) : Prop :=
  ∀ {a b : RALinkedState} {rel next t lc}, lc ∈ c.children →
    decodeLinkedAt c.image a.pc = some (.callRel32 rel, next) →
    applyRel32 next rel = some lc.targetOff → a.pc = b.pc →
    c.atPc a.pc = some t → CtTaintAgree t a b →
    c.childTrace lc (mkCallChildInit a next c.rr) = c.childTrace lc (mkCallChildInit b next c.rr)

structure CtSite.Contracts (c : CtSite) : Prop where
  unique : ∀ {l r}, l ∈ c.children → r ∈ c.children → l.targetOff = r.targetOff → l = r
  abi : ∀ l ∈ c.children, CalleeInterfaceHolds l
  ct : c.ChildrenCT

def CtSite.Aligned (c : CtSite) (a b : RALinkedState) : Prop :=
  a.pc = b.pc ∧ a.halted = b.halted ∧
  (a.halted = false → ∃ t, c.atPc a.pc = some t ∧ CtTaintAgree t a b)

private theorem live_step {c : CtSite} {h a x tr} (st : c.Step h a x tr) : a.halted = false := by
  cases st <;> assumption

private theorem branch_agree {cc rel t post v calls a b}
    (h : ctStepInst (.base (.jccRel32 cc rel)) t v calls = some post)
    (ag : CtTaintAgree t a b) (disclosed : v = true → evalCond cc a.flags = evalCond cc b.flags) :
    evalCond cc a.flags = evalCond cc b.flags := by
  cases hv : v with
  | true => exact disclosed hv
  | false =>
    have ht : t.flags = true := by
      cases hf : t.flags with
      | false => simp [ctStepInst, ctWritesRbp, ctWriteDst, ctStepInstCore, hf, hv] at h
      | true => rfl
    rw [ag.2.2 ht]

private theorem one_step {c : CtSite} {bit h g a b x y tr ur}
    (checked : c.Checked) (contracts : c.Contracts)
    (sa : c.Safe bit h a) (sb : c.Safe bit g b) (sync : c.Aligned a b)
    (ha : c.Step h a x tr) (hb : c.Step g b y ur) : tr = ur ∧ c.Aligned x y := by
  have la := live_step ha
  have lb := live_step hb
  have pc := sync.1
  obtain ⟨t, atA, ag⟩ := sync.2.2 la
  have atB : c.atPc b.pc = some t := pc ▸ atA
  obtain ⟨pa, da, fa⟩ := sa (.refl a) la t atA
  obtain ⟨pb, db, fb⟩ := sb (.refl b) lb t atB
  obtain ⟨inst, n, u, dec, transfer, edges⟩ := CtSite.fetch checked atA
  have decB : decodeLinkedAt c.image b.pc = some (inst, n) := pc ▸ dec
  have branch : ∀ cc rel, inst = .base (.jccRel32 cc rel) →
      evalCond cc a.flags = evalCond cc b.flags := by
    intro cc rel eq
    subst inst
    exact branch_agree transfer ag fun v => (da _ _ _ dec v).trans
      (db _ _ _ decB (by rw [← pc]; exact v)).symm
  have leaks := ctStepInst_leak_eq inst t u _ _ a b pc transfer ag (fun cc r he _ => branch cc r he)
  cases ha with
  | nonCall _ i k _ d1 s1 =>
    rw [dec] at d1; cases d1
    cases hb with
    | nonCall _ j m _ d2 s2 =>
      rw [decB] at d2; cases d2
      have nextAg := ctNonCall_agree transfer ag pa pb s1 s2
      obtain ⟨ps, hs, go⟩ := ctNonCall_edge la lb s1 s2 branch edges
      refine ⟨leaks, ps, hs, fun live => ?_⟩
      obtain ⟨v, lookup, le⟩ := go live
      exact ⟨v, lookup, ctTaintAgree_mono le nextAg⟩
    | callRel32 r m _ _ _ _ _ _ d2 _ _ _ _ _ _ _ _ =>
      rw [decB] at d2
      obtain ⟨eq, _⟩ := Prod.mk.inj (Option.some.inj d2)
      rw [eq] at s1; contradiction
  | callRel32 r k target l f p out _ d1 align1 tgt ml ol _ dis1 pre1 ret1 =>
    rw [dec] at d1
    obtain ⟨eq, en⟩ := Prod.mk.inj (Option.some.inj d1)
    subst inst; subst n
    cases hb with
    | nonCall _ j m _ d2 s2 =>
      rw [decB] at d2; cases d2; contradiction
    | callRel32 r' m target' l' f' p' out' _ d2 align2 tgt' ml' ol' _ dis2 pre2 ret2 =>
      rw [decB] at d2; cases d2
      rw [tgt] at tgt'; cases tgt'
      have eqL := contracts.unique ml ml' (ol.trans ol'.symm)
      subst l'
      have toL : applyRel32 k r = some l.targetOff := by rw [ol]; exact tgt
      have child := contracts.ct (a := a) (b := b) ml dec toL pc atA ag
      refine ⟨by rw [leaks, child], rfl, rfl, fun _ => ?_⟩
      have pr1 := fa _ _ _ ml dec toL
      have pr2 := fb _ _ _ ml decB toL
      have after := ctCall_agree h g p p' transfer ag pr1 pr2 (contracts.abi l ml)
        dis1 dis2 pre1 pre2 ret1 ret2 align1 align2
      simp only [ctSuccOk] at edges
      split at edges
      · contradiction
      · rename_i v he
        exact ⟨v, he, ctTaintAgree_mono edges after⟩

private theorem lockstep {c : CtSite} {bit h g a b x y tr ur n m}
    (checked : c.Checked) (contracts : c.Contracts)
    (sa : c.Safe bit h a) (sb : c.Safe bit g b) (sync : c.Aligned a b)
    (ra : c.Run h n a x tr) (rb : c.Run g m b y ur)
    (hx : x.halted = true) (hy : y.halted = true) : n = m ∧ tr = ur := by
  induction ra generalizing b m ur with
  | refl =>
    cases rb with
    | refl => exact ⟨rfl, rfl⟩
    | step st _ => have bad := sync.2.1.trans (live_step st); rw [hx] at bad; contradiction
  | step st rest ih =>
    cases rb with
    | refl => have bad := sync.2.1.symm.trans (live_step st); rw [hy] at bad; contradiction
    | step st' rest' =>
      obtain ⟨obs, aligned⟩ := one_step checked contracts sa sb sync st st'
      obtain ⟨count, traces⟩ := ih (CtSite.advance sa st) (CtSite.advance sb st') aligned rest' hx
      exact ⟨congrArg Nat.succ count, by rw [obs, traces]⟩

/-- Equal complete leakage, including child events, across independent havoc
schedules. No equal-length, post-agreement or matched-control hypothesis. -/
theorem checkCtCfg_sound {c : CtSite} {bit h g a b x y tr ur n m}
    (checked : c.Checked) (contracts : c.Contracts)
    (sa : c.Safe bit h a) (sb : c.Safe bit g b)
    (aa : a.pc = c.base) (bb : b.pc = c.base)
    (la : a.halted = false) (lb : b.halted = false) (ag : CtTaintAgree c.entry a b)
    (ra : c.Run h n a x tr) (rb : c.Run g m b y ur)
    (hx : x.halted = true) (hy : y.halted = true) : n = m ∧ tr = ur := by
  obtain ⟨t, first, le⟩ := CtSite.start checked
  exact lockstep checked contracts sa sb
    ⟨aa.trans bb.symm, la.trans lb.symm, fun _ =>
      ⟨t, by rw [aa]; exact first, ctTaintAgree_mono le ag⟩⟩ ra rb hx hy

-- Static instantiations. The placement premise speaks about the whole byte
-- list, including the suffix against which the last instruction decodes.
-- A certificate for the standalone body does not assert any child contract.
inductive Protocol where | seal | openAead | kem | dsa

def Protocol.site (env : CtSite) : Protocol → CtSite
  | .seal => { env with
      base := offAeadSeal, prog := aeadSealComposedInsts, inv := aeadSealCtInv
      entry := ⟨pubAeadMask, 0, false⟩, verdictPcs := [], allowCalls := true }
  | .openAead => { env with
      base := offAeadOpen, prog := aeadOpenComposedInsts, inv := aeadOpenCtInv
      entry := ⟨pubAeadMask, 0, false⟩, verdictPcs := [1538], allowCalls := true }
  | .kem => { env with
      base := offMlKemCorePipeline, prog := mlkemCorePipelineInsts, inv := mlkemCorePipelineCtInv
      entry := ⟨pubKemMask, 0, false⟩, verdictPcs := [], allowCalls := true }
  | .dsa => { env with
      base := offMlDsaVerifyPipe, prog := mldsaVerifyPipelineInsts, inv := mldsaVerifyPipelineCtInv
      entry := ⟨pubDsaMask, 0, false⟩, verdictPcs := [], allowCalls := true }

def Protocol.bytes : Protocol → List UInt8
  | .seal => aeadSealComposedBytes
  | .openAead => aeadOpenComposedBytes
  | .kem => mlkemCorePipelineBytes
  | .dsa => mldsaVerifyPipelineBytes

theorem placed_protocol_checked (p : Protocol) (env : CtSite)
    (placed : X86_64CallLinkSem.hasBytesAt env.image (p.site env).base p.bytes) :
    (p.site env).Checked := by
  constructor
  · cases p
    · exact aeadSeal_ct_cfg_validates
    · exact aeadOpen_ct_cfg_validates_with_verdict
    · exact mlkemCorePipeline_ct_cfg_validates
    · exact mldsaVerifyPipeline_ct_cfg_validates
  · apply decode_placed_caller
    · have eq : encodeLinkedProg (p.site env).prog = p.bytes := by
        cases p
        · exact aeadSeal_encode_eq_chunks
        · exact aeadOpen_encode_eq_chunks
        · exact mlkemCorePipeline_encode_eq_chunks
        · exact mldsaVerifyPipeline_encode_eq_chunks
      rw [eq]; cases p <;> exact placed
    · cases p <;> rfl

theorem differing_child_trace_refuses_composition {c : CtSite}
    {a b : RALinkedState} {rel next t lc} (mem : lc ∈ c.children)
    (dec : decodeLinkedAt c.image a.pc = some (.callRel32 rel, next))
    (target : applyRel32 next rel = some lc.targetOff) (pc : a.pc = b.pc)
    (inv : c.atPc a.pc = some t) (agree : CtTaintAgree t a b)
    (diff : c.childTrace lc (mkCallChildInit a next c.rr) ≠
      c.childTrace lc (mkCallChildInit b next c.rr)) : ¬ c.Contracts :=
  fun valid => diff (valid.ct mem dec target pc inv agree)

end NobleWholeProtocolCryptoByteProof

#print axioms NobleWholeProtocolCryptoByteProof.checkCtCfg_sound
#print axioms NobleWholeProtocolCryptoByteProof.placed_protocol_checked
#print axioms NobleWholeProtocolCryptoByteProof.differing_child_trace_refuses_composition
