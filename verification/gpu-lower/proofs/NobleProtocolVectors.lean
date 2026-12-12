import NobleProtocolExecution

/-!
Concrete kernel proofs and interpreter tests for the placed image.
An equality (or inequality) comparison requires two successful executions,
including their prescribed outputs. A `#guard` is not a kernel theorem.
-/
namespace NobleProtocolExecution
open NobleMemSem (Mem)
open X86_64RegAllocSem (readMem64Le)
open X86_64RegAllocLinkedSem (raDefaultHavoc)
open NobleWholeProtocolCryptoByteProof
open NobleProtocolSuccess (sealInit)
open NobleRfc8439Sem (aeadSeal rfc282Key rfc282Nonce rfc282Aad rfc282SamplePt)

set_option maxRecDepth 65536

-- Small nonempty RFC 8439 case, with AAD and a partial block. Compare with the
-- independent specification, not a seal/open round trip on the same code.
def sealedSample := aeadSeal rfc282Key rfc282Nonce rfc282Aad rfc282SamplePt

def readBytes (m : Mem) (addr : BitVec 64) (n : Nat) : List Nat :=
  (List.range n).map fun j => (m (addr + BitVec.ofNat 64 j)).toNat

def aeadVector (decrypt badTag : Bool) : Vector :=
  let tag := if badTag then sealedSample.2.set 0 (sealedSample.2.headD 0 ^^^ 1) else sealedSample.2
  let ctx := rfc282Key ++ rfc282Nonce ++ [0,0,0,0] ++ (if decrypt then tag else [])
  let io := rfc282Aad ++ if decrypt then sealedSample.1 else rfc282SamplePt
  let plaintext := if badTag then List.replicate 20 0 else rfc282SamplePt
  let mem := fun a : BitVec 64 => UInt8.ofNat (if a.toNat < 0x20000 then
    ctx.getD (a - 0x10000#64).toNat 0 else io.getD (a - 0x20000#64).toNat 0)
  { base := if decrypt then offAeadOpen else offAeadSeal
    code := if decrypt then aeadOpenComposedBytes else aeadSealComposedBytes
    bound := if decrypt then aeadOpenComposedStaticStackBound else aeadSealComposedStaticStackBound
    init := { sealInit with rdx := 12#64, rcx := 20#64, mem0 := mem }
    expected := if badTag then BitVec.ofInt 64 (-33) else 20#64
    calls := if decrypt then (if badTag then 2 else 3) else 2
    output := fun m => readBytes m 0x20000#64 12 == rfc282Aad &&
      readBytes m 0x2000c#64 20 == (if decrypt then plaintext else sealedSample.1) &&
      readBytes m 0x10030#64 16 == (if decrypt then tag else sealedSample.2) }

-- Identity polynomial times g, then modular add/subtract, checking every coefficient.
def wordAt (width i x : Nat) : UInt8 := UInt8.ofNat (x >>> (8 * (i % width)))

def kemG (i : Nat) := (i * 13 + 5) % 3329
def kemE (i : Nat) := (i * 7 + 11) % 3329
def kemH (i : Nat) := (kemG i + kemE i) % 3329

def kemVector (mismatch : Bool) : Vector :=
  let mem := fun a : BitVec 64 =>
    let i := (a - 0x20000#64).toNat
    let j := (a - 0x10000#64).toNat
    if 1024 ≤ j && j < 1056 then (0x11 : UInt8)
    else if 1056 ≤ j && j < 1088 then 0x55
    else if 1280 ≤ j && j < 1792 then wordAt 2 j (kemE ((j-1280)/2))
    else if i = 0 then 1
    else if 512 ≤ i && i < 1024 then wordAt 2 i (kemG ((i-512)/2))
    else if 1536 ≤ i && i < 2048 then
      wordAt 2 i (kemH ((i-1536)/2)) ^^^ (if mismatch && i == 1736 then 1 else 0)
    else 0
  { base := offMlKemCorePipeline, code := mlkemCorePipelineBytes
    bound := mlkemCorePipelineStaticStackBound
    init := { sealInit with rdx := 1#64, rcx := 0#64, mem0 := mem }
    expected := if mismatch then 0#64 else 1#64
    calls := 5
    output := fun m => readBytes m 0x10480#64 32 == List.replicate 32 (if mismatch then 0x55 else 0x11) &&
      (List.range 512).all fun i => m (0x20400#64 + BitVec.ofNat 64 i) == wordAt 2 i (kemH (i/2)) }

def dsaZ (i : Nat) := (i * 4099 + 123) % 8380417
def dsaT (i : Nat) := (i * 7919 + 456) % 8380417

def dsaVector : Vector :=
  let mem := fun a : BitVec 64 =>
    let i := (a - 0x20000#64).toNat
    let j := (a - 0x10000#64).toNat
    if 2048 ≤ j && j < 2176 then UInt8.ofNat ((j % 64) * 23 + 7)
    else if 2240 ≤ j && j < 3264 then wordAt 4 j (dsaT ((j-2240)/4))
    else if i = 0 then 1
    else if 1024 ≤ i && i < 2048 then wordAt 4 i (dsaZ ((i-1024)/4))
    else 0
  { base := offMlDsaVerifyPipe, code := mldsaVerifyPipelineBytes
    bound := mldsaVerifyPipelineStaticStackBound
    init := { sealInit with rdx := 524167#64, rcx := 75#64, mem0 := mem }
    expected := 0#64
    calls := 5
    output := fun m => readMem64Le m 0x10880#64 == 1#64 && (List.range 1024).all fun i =>
      m (0x20800#64 + BitVec.ofNat 64 i) == wordAt 4 i ((dsaZ (i/4) + 8380417 - dsaT (i/4)) % 8380417) }

open NobleProtocolSuccess (placedEntryState sealWritable)
open X86_64RegAllocLinkedSem (RALinkedState decodeLinkedAt ExecRALinked)
open X86_64RegAllocSem (applyRel32)

-- A prefix stops at the first CALL, not at RET. Unlike the standalone
-- entries, these proofs also establish the next fetch and target in image.
-- Carry the exact suffix between sequential fetches. No assumption about
-- instruction size or branch direction: each successor supplies its own PC.
private def cursorNext (pc target : Nat) (bs : List UInt8) (ok : image.drop pc = bs) :
    { cs : List UInt8 // image.drop target = cs } :=
  if h : pc ≤ target then
    ⟨bs.drop (target - pc), by rw [← ok, List.drop_drop, Nat.add_sub_of_le h]⟩
  else ⟨image.drop target, rfl⟩

def nextN (v : Vector) : Nat → (s : RALinkedState) → (bs : List UInt8) →
    (image.drop s.pc = bs) → Option RALinkedState
  | 0, s, _, _ => some s
  | n+1, s, bs, ok => do
    let t ← stepAt v.init.readable sealWritable raDefaultHavoc s bs ok
    let c := cursorNext s.pc t.val.1.pc bs ok
    nextN v n t.val.1 c.val c.property
def entry (v : Vector) := placedEntryState v.init v.bound (fun _ => 0xa5) v.base

theorem nextN_sound {v n s t bs ok} (run : nextN v n s bs ok = some t) :
    ∃ tr, ∀ labels, ExecRALinkedCtLogged image (table labels) v.init.readable sealWritable
      raDefaultHavoc (childTrace sealWritable) n s t tr := by
  induction n generalizing s bs with
  | zero => cases run; exact ⟨[], fun _ => .refl _⟩
  | succ n ih =>
    rw [nextN] at run
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨u, _, tail⟩ := run
    obtain ⟨tr, rest⟩ := ih tail
    exact ⟨u.val.2 ++ tr, fun labels => .step (u.property labels) (rest labels)⟩

-- `nextN` counts parent steps, including complete synchronous CALLs. Its
-- soundness lemma supplies the actual execution trace for any contract labels.
private def completeB (v : Vector) (n : Nat) : Bool :=
  match nextN v n (entry v) _ rfl with
  | none => false
  | some s => s.halted && decide (v.result s)

def Complete (v : Vector) (n : Nat) :=
  ∃ tr, v.Executed raDefaultHavoc (fun _ => 0xa5) n tr

private theorem complete_sound {v n}
    (layout : X86_64CallLinkSem.hasBytesAt image v.base v.code)
    (disjoint : apart v.init.rsp0 v.bound v.init.readable sealWritable = true)
    (ok : completeB v n = true) : Complete v n := by
  unfold completeB at ok
  split at ok
  · contradiction
  · rename_i s hs
    obtain ⟨tr, run⟩ := nextN_sound hs
    obtain ⟨halt, pass⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact ⟨tr, layout, apart_sound disjoint, n, s, Nat.le_refl n, halt, of_decide_eq_true pass,
      fun labels => ⟨run labels, NobleWholeProtocolCryptoByteProof.execRALinkedCtLogged_sound_execRALinked (run labels)⟩⟩

-- These prefixes prove the first target and ABI at the placed caller's actual PC.
def FirstCall (v : Vector) (n target : Nat) : Prop :=
  ∃ (s : RALinkedState), ∃ tr rel next, s.halted = false ∧ s.callCount = 0 ∧ s.regs .rdx = 1#64 ∧
    s.peakStack + 8 ≤ v.bound ∧ (s.regs .rsp).toNat % 16 = 0 ∧
    decodeLinkedAt image s.pc = some (.callRel32 rel, next) ∧ applyRel32 next rel = some target ∧
    ∀ labels, ExecRALinkedCtLogged image (table labels) v.init.readable sealWritable
      raDefaultHavoc (childTrace sealWritable) n (entry v) s tr

private def firstCallB (v : Vector) (n target : Nat) : Bool :=
  match nextN v n (entry v) _ rfl with
  | none => false
  | some s => match decodeLinkedAt image s.pc with
    | some (.callRel32 rel, next) =>
      !s.halted && s.callCount == 0 && s.regs .rdx == 1#64 &&
        decide (s.peakStack + 8 ≤ v.bound) && (s.regs .rsp).toNat % 16 == 0 &&
        applyRel32 next rel == some target
    | _ => false

private theorem firstCall_sound {v n target} (ok : firstCallB v n target = true) :
    FirstCall v n target := by
  unfold firstCallB at ok
  split at ok
  · contradiction
  · rename_i s hs
    obtain ⟨tr, run⟩ := nextN_sound hs
    split at ok
    · rename_i rel next dec
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ := ok
      exact ⟨s, tr, rel, next, a, b, c, d, e, dec, f, run⟩
    · contradiction

set_option maxHeartbeats 120000000

theorem seal_linked_entry : FirstCall (aeadVector false false) 25 offChaCha20Block :=
  firstCall_sound (by decide +kernel)

theorem open_linked_entry : FirstCall (aeadVector true false) 25 offChaCha20Block :=
  firstCall_sound (by decide +kernel)

theorem kem_linked_entry : FirstCall (kemVector false) 17 offMlKem1024Ntt :=
  firstCall_sound (by decide +kernel)

theorem dsa_linked_entry : FirstCall (dsaVector) 16 offMlDsa87Ntt :=
  firstCall_sound (by decide +kernel)

-- Even the empty message computes and checks the 16-byte tag. Unlike a
-- seal/open round trip, the expected tag comes from the independent spec.
-- Full linked execution through RET, including the partial block. These
-- closed theorems check every output byte against the RFC model, the ABI,
-- and the measured stack bound. They do not quantify over other messages.

theorem seal_sample : Complete (aeadVector false false) 1123 :=
  complete_sound seal_placed (by decide +kernel) (by decide +kernel)

theorem open_sample : Complete (aeadVector true false) 1141 :=
  complete_sound open_placed (by decide +kernel) (by decide +kernel)

def kat (v : Vector) := check v raDefaultHavoc (fun _ => 0xa5) 50000

-- Tail recursion keeps long SIMD traces off the interpreter stack.
private def eqTrace : Trace → Trace → Bool
  | [], [] => true
  | x :: xs, y :: ys => if x = y then eqTrace xs ys else false
  | _, _ => false

private theorem eqTrace_iff (a b : Trace) : eqTrace a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [eqTrace]
  | cons x xs ih =>
    cases b with
    | nil => simp [eqTrace]
    | cons y ys => by_cases h : x = y <;> simp [eqTrace, h, ih]

def sameTrace (v w : Vector) : Option Bool := do
  let a ← kat v
  let b ← kat w
  return eqTrace a b

theorem sameTrace_sound {v w : Vector} {same : Bool} (ok : sameTrace v w = some same) :
    ∃ a b, v.Executed raDefaultHavoc (fun _ => 0xa5) 50000 a ∧
      w.Executed raDefaultHavoc (fun _ => 0xa5) 50000 b ∧ (same = true ↔ a = b) := by
  simp only [sameTrace, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok
  obtain ⟨a, ha, b, hb, rfl⟩ := ok
  exact ⟨a, b, check_sound ha, check_sound hb, eqTrace_iff a b⟩

#guard (kat (aeadVector false false)).isSome
#guard sameTrace (aeadVector true false) (aeadVector true true) == some false
#guard sameTrace (kemVector false) (kemVector true) == some true
#guard (kat dsaVector).isSome
#guard (kat { dsaVector with base := 0 }).isNone
#guard (kat { kemVector false with bound := 8 }).isNone
#guard (sameTrace { dsaVector with base := 0 } dsaVector).isNone

end NobleProtocolExecution

#print axioms NobleProtocolExecution.seal_sample
#print axioms NobleProtocolExecution.open_sample
#print axioms NobleProtocolExecution.sameTrace_sound
