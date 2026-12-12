import NobleProtocolSuccess
import NobleChaCha20SimdByteProof
import NobleNttAvx2SimdByteProof
import Std.Data.HashMap.Lemmas

/-!
Concrete linked replay. Unlike the standalone entry lemmas, every fetch uses
package-relative PCs. The six child executors consume the bytes at the resolved
call target. No caller-provided oracle computes a return value or memory effect.

`check_sound` turns a passing run into an `ExecRALinked` witness for that input,
stack and havoc schedule. The interpreter regressions in `NobleProtocolVectors` are NOT
kernel proofs of the checks or all-input refinements. No `CalleeInterfaceHolds`
or constant-time claim is inferred from a finite run.
-/
namespace NobleProtocolExecution
open NobleMemSem (Mem MemRange inAnyRangeB noWrapB rangesDisjointB)
open X86_64MemSem (MemAbiInitState MemAbiPostState)
open X86_64RegAllocSem (RegFile X86Flags readMem64Le applyRel32 updateReg)
open X86_64CallLinkSem (CalleeContract StackMemDisjoint stackRange)
open X86_64RegAllocLinkedSem (RALinkedState RALinkedCallee RAHavoc ExecRALinked
  mkInitialRAState applyCallPostRegs inStackRegionB stepRANonCall decodeLinkedAt)
open NobleWholeProtocolCryptoByteProof
open NobleCryptoRegAllocByteProof (aeadCtVerifyRegAllocChunks mlkemCtSelectRegAllocChunks
  mlDsa87VerifyGateRegAllocChunks)
open NobleChaCha20SimdByteProof (chacha20SimdBytes stepSimd SimdState)
open NobleNttAvx2SimdByteProof (mlkem1024NttAvx2Bytes mlDsa87NttAvx2Bytes stepNtt NttState)
open NobleProtocolSuccess (sealWritable placedEntryState)

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def image : List UInt8 :=
  aeadCtVerifyRegAllocChunks.flatten ++ chacha20SimdBytes ++ mlkem1024NttAvx2Bytes ++
  mlDsa87NttAvx2Bytes ++ mlkemCtSelectRegAllocChunks.flatten ++ mlDsa87VerifyGateRegAllocChunks.flatten ++
  aeadSealComposedBytes ++ aeadOpenComposedBytes ++ mlkemCorePipelineBytes ++ mldsaVerifyPipelineBytes

-- These are statements about the shared image used for every step, not a
-- symbol padded with zeros where the callees should be.
open X86_64CallLinkSem (hasBytesAt)

theorem image_length : image.length = linkedPrefixTotalLen := rfl

theorem seal_placed : hasBytesAt image offAeadSeal aeadSealComposedBytes := by
  unfold hasBytesAt; rfl

theorem open_placed : hasBytesAt image offAeadOpen aeadOpenComposedBytes := by
  unfold hasBytesAt; rfl

theorem kem_placed : hasBytesAt image offMlKemCorePipeline mlkemCorePipelineBytes := by
  unfold hasBytesAt; rfl

theorem dsa_placed : hasBytesAt image offMlDsaVerifyPipe mldsaVerifyPipelineBytes := by
  unfold hasBytesAt; rfl

inductive Decoder where | scalar | chacha | ntt

structure Child where
  offset : Nat
  code : List UInt8
  -- Exclusive of the return address; StepRALinked counts the push separately.
  frame : Nat
  decoder : Decoder

def children : List Child := [
  ⟨offCtVerify, aeadCtVerifyRegAllocChunks.flatten, 16, .scalar⟩,
  ⟨offChaCha20Block, chacha20SimdBytes, 72, .chacha⟩,
  ⟨offMlKem1024Ntt, mlkem1024NttAvx2Bytes, 8, .ntt⟩,
  ⟨offMlDsa87Ntt, mlDsa87NttAvx2Bytes, 8, .ntt⟩,
  ⟨offMlKem1024FoSelect, mlkemCtSelectRegAllocChunks.flatten, 80, .scalar⟩,
  ⟨offMlDsa87VerifyGate, mlDsa87VerifyGateRegAllocChunks.flatten, 80, .scalar⟩]

theorem children_match_layout :
    children.map (fun c => PlacedCalleeSpec.mk c.offset c.code.length c.frame) =
      wholeProtocolPlacedCallees := rfl

open NobleCtLeakageByteSem (CtLeakEvent instLeakEvents)
open X86_64RegAllocSem (evalCond)
open NobleChaCha20SimdByteProof (decodeSimdAt)
open NobleNttAvx2SimdByteProof (decodeNttAvx2At evalMemAddr)

abbrev Trace := List CtLeakEvent

def relocate (base : Nat) : CtLeakEvent → CtLeakEvent
  | .fetchPc pc => .fetchPc (base + pc)
  | .branch pc b => .branch (base + pc) b
  | .memLoad a w => .memLoad a w
  | .memStore a w => .memStore a w

-- Each observation is from the pre-state and the exact instruction consumed by
-- the corresponding step. In particular LEA and CMOV do not read memory.
private def chachaEvents (code : List UInt8) (s : SimdState) : Option Trace := do
  let (i, _) ← decodeSimdAt code s.pc
  let addr := fun r (d : BitVec 8) => s.regs r + d.signExtend 64
  let events : Trace := match i with
    | .ret => [.memLoad (s.regs .rsp) 8]
    | .jmpRel32 _ => [.branch s.pc true]
    | .jccRel8 cc _ | .jccRel32 cc _ => [.branch s.pc (evalCond cc s.flags)]
    | .loadU8Zero _ r => [.memLoad (s.regs r) 1]
    | .storeU8Zero r _ => [.memStore (s.regs r) 1]
    | .loadU32Disp8 _ r d => [.memLoad (addr r d) 4]
    | .loadU64Disp8 _ r d => [.memLoad (addr r d) 8]
    | .vmovdquLoad128 _ r d => [.memLoad (addr r d) 16]
    | .vmovdquStore128 r d _ => [.memStore (addr r d) 16]
    | .cmpRI8 .. | .cmpRI32 .. | .testRR64 .. | .movRR64 .. | .movImm32Z ..
    | .movImm32Sext .. | .movImm64 .. | .xor32RR .. | .addRI8 .. | .subRI8 ..
    | .sub32RI8 .. | .shlRI8 .. | .orRR64 .. | .leaDisp32 .. | .vmovdqaRR128 ..
    | .vmovqFromGpr .. | .vpunpcklqdq128 .. | .vpaddd128 .. | .vpxor128 ..
    | .vpshufd128 .. | .vprold128 .. | .vzeroupper => []
  return .fetchPc s.pc :: events

def nttEvents (code : List UInt8) (s : NttState) : Option Trace := do
  let (i, _) ← decodeNttAvx2At code s.pc
  let addr := evalMemAddr s.regs
  let events : Trace := match i with
    | .ret => [.memLoad (s.regs .rsp) 8]
    | .jccRel8 cc _ | .jccRel32 cc _ => [.branch s.pc (evalCond cc s.flags)]
    | .loadU16Z _ a | .vpbroadcastwM _ a => [.memLoad (addr a) 2]
    | .storeU16 a _ => [.memStore (addr a) 2]
    | .loadU32Z _ a | .vmovdLoad _ a | .vpbroadcastdM _ a => [.memLoad (addr a) 4]
    | .storeU32 a _ => [.memStore (addr a) 4]
    | .vmovdquLoad wide _ a => [.memLoad (addr a) (if wide then 32 else 16)]
    | .vmovdquStore a _ => [.memStore (addr a) 32]
    | .vmovqLoad _ a => [.memLoad (addr a) 8]
    | .cmpRI8 .. | .cmpRI32 .. | .cmpRR64 .. | .movRR64 .. | .movRR32Z ..
    | .movImm32Z .. | .movImm32Sext .. | .xor32RR .. | .addRR64 .. | .addRI8 ..
    | .subRR64 .. | .subRI8 .. | .andRI8 .. | .andRI32 .. | .orRR64 .. | .shlRI8 ..
    | .shrRI8 .. | .imulRR64 .. | .imulRRI8 .. | .imulRRI32 .. | .lea64 ..
    | .cmovae64 .. | .vmovdFromGpr .. | .vpbroadcastwR .. | .vpbroadcastdR ..
    | .vpaddw .. | .vpsubw .. | .vpmullw .. | .vpmulhw .. | .vpsrawI .. | .vpaddd ..
    | .vpsubd .. | .vpsubq .. | .vpmulld .. | .vpmuldq .. | .vpsradI .. | .vpsrlqI ..
    | .vpblendd .. | .vpand .. | .vperm2i128 .. | .vpermq .. | .vpshufd ..
    | .vpunpcklwd .. | .vpunpckldq .. | .vpunpckhdq .. | .vpunpcklqdq ..
    | .vpunpckhqdq .. | .vzeroupper => []
  return .fetchPc s.pc :: events

-- Both SIMD interpreters stop at RET, before its pop. Measure RSP on every
-- decoded instruction and use the actual return slot, not the expected PC.
def vectorRun {S : Type} (step : S → Option (Sum S S)) (events : S → Option Trace)
    (regs : S → RegFile) (rsp : BitVec 64) (bound : Nat) :
    Nat → S → Nat → Trace → Option ((S × Nat) × Trace)
  | 0, _, _, _ => none
  | n+1, s, peak, rev => do
    let d := (rsp - regs s .rsp).toNat
    guard (decide (d ≤ bound))
    let obs ← events s
    let acc := obs.reverse ++ rev
    match ← step s with
    | .inl next => vectorRun step events regs rsp bound n next (max d peak) acc
    | .inr last => return ((last, max d peak), acc.reverse)

def postOf (r : RegFile) (f : X86Flags) (m : Mem) (ret : BitVec 64) : MemAbiPostState where
  rax := r .rax
  rbx := r .rbx
  rbp := r .rbp
  r12 := r .r12
  r13 := r .r13
  r14 := r .r14
  r15 := r .r15
  rsp := r .rsp
  retPc := ret
  flags := { zf := f.zf, sf := f.sf, of := f.of_, cf := f.cf }
  mem := m

def vectorPost (r : RegFile) (f : X86Flags) (m : Mem) : MemAbiPostState :=
  postOf (updateReg r .rsp (r .rsp + 8#64)) f m (readMem64Le m (r .rsp))

-- A transform writes tens of thousands of individual bytes. The reference
-- functional memory nests one closure per byte; reading an untouched byte
-- then exhausts the interpreter stack. Keep the latest byte per address.
-- The invariant below relates *all* addresses, not just the output window.
open NobleNttAvx2SimdByteProof (NttAvx2Inst stepInst lo32)
open X86_64RegAllocSuperoptSem (Ymm getByte writeYmm256Aux)
open NobleMemSem (writeU8Bv)

private structure Overlay where
  base : Mem
  bytes : Std.HashMap (BitVec 64) UInt8

private def Overlay.view (o : Overlay) : Mem := fun a =>
  match o.bytes[a]? with
  | some b => b
  | none => o.base a

private def Overlay.put (o : Overlay) (a : BitVec 64) (v : BitVec 8) : Overlay :=
  { o with bytes := o.bytes.insert a (UInt8.ofBitVec v) }

private theorem Overlay.view_put (o : Overlay) (a : BitVec 64) (v : BitVec 8) :
    (o.put a v).view = writeU8Bv o.view a v := by
  funext p
  by_cases h : a = p
  · subst p; simp [view, put]
  · simp [view, put, Std.HashMap.getElem?_insert, h, Ne.symm h]

private def Overlay.storeVector (o : Overlay) (a : BitVec 64) (v : Ymm) : Nat → Overlay
  | 0 => o
  | n + 1 => (o.storeVector a v n).put (a + BitVec.ofNat 64 n) (getByte v n)

private theorem Overlay.view_vector (o : Overlay) (a : BitVec 64) (v : Ymm) (n : Nat) :
    (o.storeVector a v n).view = writeYmm256Aux o.view a v n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [storeVector, view_put, ih, writeYmm256Aux]

private def Overlay.store (o : Overlay) (s : NttState) : NttAvx2Inst → Overlay
  | .vmovdquStore d r => o.storeVector (evalMemAddr s.regs d) (s.ymms r) 32
  | .storeU16 d r =>
    let a := evalMemAddr s.regs d
    let v := BitVec.extractLsb' 0 16 (s.regs r)
    (o.put a (v.extractLsb' 0 8)).put (a + 1#64) (v.extractLsb' 8 8)
  | .storeU32 d r =>
    let a := evalMemAddr s.regs d
    let v := lo32 (s.regs r)
    let lo := (o.put a (v.extractLsb' 0 8)).put (a + 1#64) (v.extractLsb' 8 8)
    (lo.put (a + 2#64) (v.extractLsb' 16 8)).put (a + 3#64) (v.extractLsb' 24 8)
  | _ => o

private theorem Overlay.view_store {o : Overlay} {rr wr pc inst s t}
    (same : o.view = s.mem) (run : stepInst rr wr pc inst s = some (.inl t)) :
    (o.store s inst).view = t.mem := by
  cases inst with
  | vmovdquStore addr src =>
    simp only [stepInst] at run
    split at run <;> cases run
    -- Use the inductive vector lemma before conversion can expand 32 writes.
    rw [store, view_vector, same]
    rfl
  | storeU16 addr src | storeU32 addr src =>
    simp only [stepInst] at run
    split at run <;> cases run
    simp only [store, view_put, same]
    rfl
  | vmovdquLoad wide dst addr =>
    simp only [stepInst] at run
    by_cases ok : NobleMemSem.inAnyRangeSpanB (evalMemAddr s.regs addr)
        (if wide then 32 else 16) rr = true <;> simp only [ok] at run <;> cases run
    exact same
  | _ =>
    simp only [stepInst] at run
    repeat split at run
    all_goals cases run
    all_goals exact same

private structure Cached where
  state : NttState
  overlay : Overlay
  consistent : overlay.view = state.mem

private def Cached.init (s : NttState) : Cached :=
  ⟨s, ⟨s.mem, ∅⟩, by funext p; simp [Overlay.view]⟩

-- RSP is read on every step, often after thousands of updates to other
-- registers. Force the sixteen projections before closing over their values.
-- Run the reference instruction, including its range checks. Replace the
-- memory *representation* only on a successful non-returning step.
private def Cached.step (rr wr : List MemRange) (code : List UInt8) (c : Cached) :
    Option (Cached ⊕ Cached) :=
  match decodeNttAvx2At code c.state.pc with
  | none => none
  | some (inst, pc) =>
    match stepInst rr wr pc inst c.state with
    | none => none
    | some (.inr t) => some (.inr (.init t))
    | some (.inl t) =>
      let o := c.overlay.store c.state inst
      some (.inl ⟨{ t with mem := o.view }, o, rfl⟩)

private theorem cached_step_exact (rr wr : List MemRange) (code : List UInt8) (c : Cached) :
    (Cached.step rr wr code c).map (Sum.map Cached.state Cached.state) =
      stepNtt rr wr code c.state := by
  unfold Cached.step stepNtt
  cases decodeNttAvx2At code c.state.pc with
  | none => rfl
  | some pair =>
    obtain ⟨inst, pc⟩ := pair
    dsimp only
    cases h : stepInst rr wr pc inst c.state with
    | none => rfl
    | some x =>
      cases x with
      | inr => rfl
      | inl t =>
        have eq := Overlay.view_store c.consistent h
        change some (Sum.inl { t with mem := (c.overlay.store c.state inst).view }) = _
        rw [eq]

private def project (p : (Cached × Nat) × Trace) := ((p.1.1.state, p.1.2), p.2)

private theorem cached_run_exact (rr wr : List MemRange) (code : List UInt8)
    (rsp : BitVec 64) (bound fuel : Nat) (c : Cached) (peak : Nat) (rev : Trace) :
    (vectorRun (Cached.step rr wr code) (fun x => nttEvents code x.state)
      (fun x => x.state.regs) rsp bound fuel c peak rev).map project =
    vectorRun (stepNtt rr wr code) (nttEvents code) NttState.regs rsp bound fuel c.state peak rev := by
  induction fuel generalizing c peak rev with
  | zero => rfl
  | succ n ih =>
    rw [vectorRun, vectorRun, ← cached_step_exact rr wr code c]
    cases hg : (guard (decide ((rsp - c.state.regs .rsp).toNat ≤ bound)) : Option Unit) with
    | none => rfl
    | some u =>
      cases u
      cases nttEvents code c.state with
      | none => rfl
      | some obs =>
        cases Cached.step rr wr code c with
        | none => rfl
        | some x =>
          cases x with
          | inl next => exact ih next _ _
          | inr => rfl

def runNtt (rr wr : List MemRange) (code : List UInt8) (rsp : BitVec 64)
    (bound fuel : Nat) (s : NttState) : Option ((NttState × Nat) × Trace) :=
  (vectorRun (Cached.step rr wr code) (fun x => nttEvents code x.state)
    (fun x => x.state.regs) rsp bound fuel (.init s) 0 []).map project

/-- Every cached execution, fault, peak and leakage event agrees with the
    original byte interpreter, on arbitrary code, fuel, ranges and memory. -/
theorem runNtt_exact (rr wr : List MemRange) (code : List UInt8) (rsp : BitVec 64)
    (bound fuel : Nat) (s : NttState) :
    runNtt rr wr code rsp bound fuel s =
      vectorRun (stepNtt rr wr code) (nttEvents code) NttState.regs rsp bound fuel s 0 [] :=
  cached_run_exact rr wr code rsp bound fuel (.init s) 0 []

-- Erase the observer, stack monitor and cache. Neither instrumentation nor
-- the returned trace can supply a state missing from the byte interpreter.
private theorem vectorRun_sound {S : Type} {step : S → Option (Sum S S)}
    {events : S → Option Trace} {regs : S → RegFile} {rsp bound fuel s peak rev t p tr}
    (exec : Nat → S → Option S)
    (unroll : ∀ n a, exec (n+1) a = match step a with
      | none => none
      | some (.inr b) => some b
      | some (.inl b) => exec n b)
    (run : vectorRun step events regs rsp bound fuel s peak rev = some ((t, p), tr)) :
    exec fuel s = some t := by
  induction fuel generalizing s peak rev with
  | zero => contradiction
  | succ n ih =>
    rw [unroll]
    rw [vectorRun] at run
    cases hg : (guard (decide ((rsp - regs s .rsp).toNat ≤ bound)) : Option Unit) with
    | none => rw [hg] at run; contradiction
    | some u =>
      cases u
      rw [hg] at run
      cases he : events s with
      | none => rw [he] at run; contradiction
      | some obs =>
        rw [he] at run
        cases hs : step s with
        | none => rw [hs] at run; contradiction
        | some out =>
          rw [hs] at run
          cases out with
          | inl next => exact ih run
          | inr last => cases run; rfl

theorem chacha_run_sound {rr wr code rsp bound fuel s t p tr}
    (run : vectorRun (stepSimd rr wr code) (chachaEvents code) SimdState.regs rsp bound
      fuel s 0 [] = some ((t, p), tr)) :
    NobleChaCha20SimdByteProof.execSimd rr wr code fuel s = some t := by
  apply vectorRun_sound (NobleChaCha20SimdByteProof.execSimd rr wr code) _ run
  intro n a
  rw [NobleChaCha20SimdByteProof.execSimd]
  cases stepSimd rr wr code a with
  | none => rfl
  | some x => cases x <;> rfl

theorem ntt_run_sound {rr wr code rsp bound fuel s t p tr}
    (run : runNtt rr wr code rsp bound fuel s = some ((t, p), tr)) :
    NobleNttAvx2SimdByteProof.execNtt rr wr code fuel s = some t := by
  rw [runNtt_exact] at run
  apply vectorRun_sound (NobleNttAvx2SimdByteProof.execNtt rr wr code) _ run
  intro n a
  rw [NobleNttAvx2SimdByteProof.execNtt]
  cases stepNtt rr wr code a with
  | none => rfl
  | some x => cases x <;> rfl

def Child.run (c : Child) (code : List UInt8) (wr : List MemRange) (fuel : Nat)
    (i : MemAbiInitState) : Option ((MemAbiPostState × Nat) × Trace) := do
  let st := mkInitialRAState i c.frame i.mem0
  let scratch : MemRange := (i.rsp0 - BitVec.ofNat 64 c.frame, BitVec.ofNat 64 c.frame)
  match c.decoder with
  | .scalar =>
    let (s, tr) ← NobleCtLeakageByteSem.execRALinkedCtLogged code i.readable wr fuel st
    return ((postOf s.regs s.flags s.mem s.retPc, s.peakStack), tr.map (relocate c.offset))
  | .chacha =>
    let start : SimdState := ⟨st.regs, fun _ => 0#256, st.flags, st.mem, 0⟩
    let ((s, peak), tr) ← vectorRun (stepSimd (scratch :: i.readable) (scratch :: wr) code)
      (chachaEvents code) SimdState.regs i.rsp0 c.frame fuel start 0 []
    return ((vectorPost s.regs s.flags s.mem, peak), tr.map (relocate c.offset))
  | .ntt =>
    let start : NttState := ⟨st.regs, fun _ => 0#256, st.flags, st.mem, 0⟩
    let ((s, peak), tr) ← runNtt i.readable wr code i.rsp0 c.frame fuel start
    return ((vectorPost s.regs s.flags s.mem, peak), tr.map (relocate c.offset))

-- No contract projection is needed for child execution. Even the scalar
-- case executes a call-free byte stream, with a measured peak and RET.
def Child.Executed (c : Child) (bs : List UInt8) (wr : List MemRange) (fuel : Nat)
    (i : MemAbiInitState) (p : MemAbiPostState) : Prop :=
  let st := mkInitialRAState i c.frame i.mem0
  let scratch : MemRange := (i.rsp0 - BitVec.ofNat 64 c.frame, BitVec.ofNat 64 c.frame)
  match c.decoder with
  | .scalar => ∀ h, ∃ n s, n ≤ fuel ∧ ExecRALinked bs [] i.readable wr h n st s ∧
      s.halted = true ∧ postOf s.regs s.flags s.mem s.retPc = p
  | .chacha => ∃ s, NobleChaCha20SimdByteProof.execSimd (scratch :: i.readable) (scratch :: wr)
      bs fuel ⟨st.regs, fun _ => 0#256, st.flags, st.mem, 0⟩ = some s ∧
      vectorPost s.regs s.flags s.mem = p
  | .ntt => ∃ s, NobleNttAvx2SimdByteProof.execNtt i.readable wr bs fuel
      ⟨st.regs, fun _ => 0#256, st.flags, st.mem, 0⟩ = some s ∧
      vectorPost s.regs s.flags s.mem = p

theorem child_run_sound {c : Child} {code wr fuel i p peak tr}
    (run : c.run code wr fuel i = some ((p, peak), tr)) :
    c.Executed code wr fuel i p := by
  unfold Child.run at run
  unfold Child.Executed
  dsimp only
  cases hd : c.decoder <;>
    simp only [hd, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at run
  · obtain ⟨⟨s, obs⟩, he, eq⟩ := run
    cases eq
    intro h
    obtain ⟨n, hn, hex, hh⟩ := NobleCtLeakageByteSem.execRALinkedCtLogged_sound_execRALinked
      (havoc := h) he
    exact ⟨n, s, hn, hex, hh, rfl⟩
  · obtain ⟨⟨⟨s, pk⟩, obs⟩, he, eq⟩ := run
    cases eq
    exact ⟨s, chacha_run_sound he, rfl⟩
  · obtain ⟨⟨⟨s, pk⟩, obs⟩, he, eq⟩ := run
    cases eq
    exact ⟨s, ntt_run_sound he, rfl⟩

-- Execution does not consult specRet or specMem. Quantify over those labels
-- rather than fabricating behavioral contracts for SIMD callees.
abbrev Labels := Nat → CalleeContract

def fuelPerCall : Nat := 100000

def Child.bind (labels : Labels) (c : Child) : RALinkedCallee where
  targetOff := c.offset
  calleeBytes := c.code
  contract := {
    fnHash := (labels c.offset).fnHash, arity := 4,
    precond := fun ctx io _ _ _ rr _ => inAnyRangeB ctx rr = true ∧ inAnyRangeB io rr = true,
    specRet := (labels c.offset).specRet, specMem := (labels c.offset).specMem,
    calleeStackBytes := c.frame, calleeFuel := fun _ => fuelPerCall,
    arity_ok := by
      intro _ _ _ _ _ _ _ _ _ _ _ h₀ h₁ h₂ h₃
      rw [h₀ (by decide), h₁ (by decide), h₂ (by decide), h₃ (by decide)]
      exact ⟨Iff.rfl, rfl, rfl⟩ }
  execFn := fun bs wr n i => (c.run bs wr n i).map (fun o => o.1.1)
  peakStackFn := fun bs wr n i => (c.run bs wr n i).map (fun o => o.1.2)

def table (labels : Labels) := children.map (Child.bind labels)

def apart (rsp : BitVec 64) (frame : Nat) (rr wr : List MemRange) : Bool :=
  let stk := stackRange rsp frame
  let ok := fun r => noWrapB r && rangesDisjointB r stk
  decide (frame + 8 < 2^64) && decide (frame ≤ rsp.toNat) && noWrapB stk && rr.all ok && wr.all ok

theorem apart_sound {rsp frame rr wr} (h : apart rsp frame rr wr = true) :
    StackMemDisjoint rsp frame rr wr := by
  simpa only [apart, StackMemDisjoint, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    and_assoc] using h

def callPost (h : RAHavoc) (s : RALinkedState) (next frame peak : Nat)
    (p : MemAbiPostState) : RALinkedState where
  regs := applyCallPostRegs p (h.callerSaved s.callCount)
  flags := h.flags s.callCount
  mem := fun a => if inStackRegionB (s.regs .rsp - 8#64) frame a
    then h.childStack s.callCount a else p.mem a
  pc := next
  halted := false
  retPc := s.retPc
  stackDepth := s.stackDepth
  peakStack := max s.peakStack (s.stackDepth + 8 + peak)
  callCount := s.callCount + 1

-- The call rule takes a total trace function. Only its value for successful
-- runs is used below, by rewriting with the same `he` as for the ABI post.
def childTrace (wr : List MemRange) (lc : RALinkedCallee) (i : MemAbiInitState) : Trace :=
  match children.find? (fun c => c.offset == lc.targetOff) with
  | none => []
  | some c => ((c.run lc.calleeBytes wr fuelPerCall i).map Prod.snd).toList.flatten

abbrev Next (rr wr : List MemRange) (h : RAHavoc) (s : RALinkedState) :=
  { t : RALinkedState × Trace // ∀ labels,
    StepRALinkedCtLogged image (table labels) rr wr h (childTrace wr) s t.1 t.2 }

def call (rr wr : List MemRange) (h : RAHavoc) (s : RALinkedState) (rel : BitVec 32)
    (next : Nat) (live : s.halted = false)
    (dec : decodeLinkedAt image s.pc = some (.callRel32 rel, next)) : Option (Next rr wr h s) :=
  match ht : applyRel32 next rel with
  | none => none
  | some tgt =>
    match hc : children.find? (fun c => c.offset == tgt) with
    | none => none
    | some c =>
      if ok : (s.regs .rsp).toNat % 16 = 0 ∧ c.offset = tgt ∧
          image.drop tgt = c.code ++ image.drop (tgt + c.code.length) ∧
          apart (s.regs .rsp - 8#64) c.frame rr wr = true ∧
          inAnyRangeB (s.regs .rdi) rr = true ∧ inAnyRangeB (s.regs .rsi) rr = true then
        match he : c.run c.code wr fuelPerCall (mkCallChildInit s next rr) with
        | none => none
        | some ((p, peak), tr) =>
          if ret : p.retPc = BitVec.ofNat 64 next ∧ p.rsp = s.regs .rsp ∧ peak ≤ c.frame ∧
              p.rbx = s.regs .rbx ∧ p.rbp = s.regs .rbp ∧ p.r12 = s.regs .r12 ∧
              p.r13 = s.regs .r13 ∧ p.r14 = s.regs .r14 ∧ p.r15 = s.regs .r15 then
            some ⟨⟨callPost h s next c.frame peak p,
              instLeakEvents (.callRel32 rel) s ++ tr⟩, by
              intro labels
              have same : childTrace wr (Child.bind labels c) (mkCallChildInit s next rr) = tr := by
                unfold childTrace
                change (match children.find? (fun d => d.offset == c.offset) with
                  | none => []
                  | some d => ((d.run c.code wr fuelPerCall (mkCallChildInit s next rr)).map Prod.snd).toList.flatten) = tr
                have hc' : children.find? (fun d => d.offset == c.offset) = some c := by
                  rw [ok.2.1]; exact hc
                rw [hc']
                simp [he]
              change StepRALinkedCtLogged image (table labels) rr wr h (childTrace wr) s
                (callPost h s next c.frame peak p) (instLeakEvents (.callRel32 rel) s ++ tr)
              rw [← same]
              refine .callRel32 s rel next tgt (Child.bind labels c) fuelPerCall peak p live dec
                ok.1 ht (List.mem_map.mpr ⟨c, List.mem_of_find?_eq_some hc, rfl⟩) ok.2.1
                ok.2.2.1 (apart_sound ok.2.2.2.1) ok.2.2.2.2 ?_
              change (c.run c.code wr fuelPerCall (mkCallChildInit s next rr)).map (fun o => o.1.1) = some p ∧
                (c.run c.code wr fuelPerCall (mkCallChildInit s next rr)).map (fun o => o.1.2) = some peak ∧ _
              rw [he]
              exact ⟨rfl, rfl, ret.1, ret.2.1⟩⟩
          else none
      else none

def stepAt (rr wr : List MemRange) (h : RAHavoc) (s : RALinkedState) (bs : List UInt8)
    (ok : image.drop s.pc = bs) : Option (Next rr wr h s) :=
  if live : s.halted = false then
    match dec : X86_64RegAllocLinkedSem.decodeLinkedPrefix bs with
    | none => none
    | some (inst, len) =>
      let next := s.pc + len
      have atPc : decodeLinkedAt image s.pc = some (inst, next) := by
        unfold decodeLinkedAt
        rw [ok, dec]
      match he : stepRANonCall rr wr inst s next with
      | some t => some ⟨(t, instLeakEvents inst s), fun _ => .nonCall s t inst next live atPc he⟩
      | none => match inst with
        | .callRel32 rel => call rr wr h s rel next live atPc
        | _ => none
  else none

def step (rr wr : List MemRange) (h : RAHavoc) (s : RALinkedState) : Option (Next rr wr h s) :=
  stepAt rr wr h s _ rfl

def replay (rr wr : List MemRange) (h : RAHavoc) :
    Nat → RALinkedState → Option (RALinkedState × Trace)
  | 0, s => if s.halted then some (s, []) else none
  | n+1, s => if s.halted then some (s, []) else do
    let t ← step rr wr h s
    let (u, tr) ← replay rr wr h n t.val.1
    return (u, t.val.2 ++ tr)

theorem replay_sound {rr wr h fuel s post tr}
    (run : replay rr wr h fuel s = some (post, tr)) :
    post.halted = true ∧ ∃ n ≤ fuel, ∀ labels,
      ExecRALinkedCtLogged image (table labels) rr wr h (childTrace wr) n s post tr := by
  induction fuel generalizing s tr with
  | zero =>
    rw [replay] at run
    split at run
    · rename_i halt; cases run; exact ⟨halt, 0, Nat.le_refl _, fun _ => .refl _⟩
    · contradiction
  | succ n ih =>
    rw [replay] at run
    split at run
    · rename_i halt; cases run; exact ⟨halt, 0, Nat.zero_le _, fun _ => .refl _⟩
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at run
      obtain ⟨t, _, ⟨p, tail⟩, last, eq⟩ := run
      cases eq
      obtain ⟨hh, k, hk, rest⟩ := ih last
      exact ⟨hh, k+1, Nat.succ_le_succ hk, fun labels => .step (t.property labels) (rest labels)⟩

structure Vector where
  base : Nat
  code : List UInt8
  bound : Nat
  init : MemAbiInitState
  expected : BitVec 64
  calls : Nat
  output : Mem → Bool

def Vector.result (v : Vector) (s : RALinkedState) : Prop :=
  s.retPc = v.init.retAddr ∧ s.regs .rsp = v.init.rsp0 + 8#64 ∧ s.stackDepth = 0 ∧
  s.regs .rbx = v.init.rbx0 ∧ s.regs .rbp = v.init.rbp0 ∧ s.regs .r12 = v.init.r12_0 ∧
  s.regs .r13 = v.init.r13_0 ∧ s.regs .r14 = v.init.r14_0 ∧ s.regs .r15 = v.init.r15_0 ∧
  s.peakStack ≤ v.bound ∧ s.callCount = v.calls ∧ s.regs .rax = v.expected ∧ v.output s.mem = true

instance (v : Vector) (s : RALinkedState) : Decidable (v.result s) := by
  unfold Vector.result
  infer_instance

def Vector.Executed (v : Vector) (h : RAHavoc) (stack : Mem) (fuel : Nat) (tr : Trace) : Prop :=
  X86_64CallLinkSem.hasBytesAt image v.base v.code ∧
  StackMemDisjoint v.init.rsp0 v.bound v.init.readable sealWritable ∧
  ∃ n s, n ≤ fuel ∧ s.halted = true ∧ v.result s ∧ ∀ labels,
    ExecRALinkedCtLogged image (table labels) v.init.readable sealWritable h (childTrace sealWritable) n
      (placedEntryState v.init v.bound stack v.base) s tr ∧
    ExecRALinked image (table labels) v.init.readable sealWritable h n
      (placedEntryState v.init v.bound stack v.base) s

-- Return the actual trace only after checking the final ABI, exact peak bound,
-- call count, return value and output bytes. A fault is never an empty trace.
def check (v : Vector) (h : RAHavoc) (stack : Mem) (fuel : Nat) : Option Trace :=
  if image.drop v.base = v.code ++ image.drop (v.base + v.code.length) ∧
      apart v.init.rsp0 v.bound v.init.readable sealWritable = true then
    match replay v.init.readable sealWritable h fuel (placedEntryState v.init v.bound stack v.base) with
    | none => none
    | some (s, tr) => if v.result s then some tr else none
  else none

theorem check_sound {v : Vector} {h : RAHavoc} {stack : Mem} {fuel : Nat} {tr : Trace}
    (ok : check v h stack fuel = some tr) : v.Executed h stack fuel tr := by
  unfold check at ok
  split at ok
  · rename_i layout
    split at ok
    · contradiction
    · rename_i s obs run
      split at ok
      · rename_i result
        cases ok
        obtain ⟨hh, n, hn, hex⟩ := replay_sound run
        exact ⟨layout.1, apart_sound layout.2, n, s, hn, hh, result,
          fun labels => ⟨hex labels, execRALinkedCtLogged_sound_execRALinked (hex labels)⟩⟩
      · contradiction
  · contradiction

end NobleProtocolExecution

#print axioms NobleProtocolExecution.children_match_layout
#print axioms NobleProtocolExecution.apart_sound
#print axioms NobleProtocolExecution.runNtt_exact
#print axioms NobleProtocolExecution.chacha_run_sound
#print axioms NobleProtocolExecution.ntt_run_sound
#print axioms NobleProtocolExecution.child_run_sound
#print axioms NobleProtocolExecution.replay_sound
#print axioms NobleProtocolExecution.check_sound
