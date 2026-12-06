/-
  NobleAuthorityInterfaceSem.lean — Astra Mandatory Composition Track 1B (`nx-comp-lean-iface`):
  Operational Protected-Event Semantics, Erasure & Machine-Event Refinement,
  Three-Fact Reusable Child Interface (`Source + Bytes + Binding -> Interface`, ZERO Axioms),
  Parametric Caller Composition (ZERO Child Instruction Unfolding), and
  Astra's First Acceptance Test (`os_step` -> `@cap_authority` -> `DrawPermit` -> GPU Framebuffer).

  Imports `X86_64StoreWorldSem` strictly read-only.
  Axiom footprint: strictly ⊆ `["Classical.choice", "Quot.sound", "propext"]`
  (0 `sorryAx`, 0 `native_decide`, 0 `bv_decide`, 0 `admit`, 0 warnings),
  verified under `nanoda_bin` (strict 8 MiB stack) and `leanchecker-paranoid --fresh`.
-/

import X86_64StoreWorldSem

namespace NobleAuthorityInterfaceSem

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem

/-! ============================================================================
    SECTION 1: Operational Protected-Event Semantics, Erasure Lemma,
               Linear Permit-Consuming Protocol Automaton (`EventTraceAuthorized`),
               Machine-Level Event Logging, and Transient-Write/Read Detection
    ============================================================================ -/

/-- Identifier of a security-protected memory region (capability table, surface table,
framebuffer, key slot, DMA ring ownership region). -/
abbrev RegionId := Nat

/-- Identifier of a designated policy authority primitive (e.g., `@cap_authority`). -/
abbrev AuthorityId := Nat

/-- Identifier of a designated protected commit sink (e.g., `@gpu_fb_commit`). -/
abbrev SinkId := Nat

/-- Structured request submitted to a designated capability/security authority. -/
structure AuthRequest where
  principal  : BitVec 64
  objectId   : BitVec 64
  generation : BitVec 64
  rights     : BitVec 64
  deriving DecidableEq, Repr

/-- Non-forgeable authority-issued permit binding `(authorityId, principal, objectId, generation, rights)`.
In `EventTraceAuthorized`, a permit can ONLY enter the active permit bag via an authorized
`invokeAuthority` event whose ground-truth authority predicate approves the exact request,
and is affinely consumed on sink commit. An ordinary integer or fabricated record cannot mint it. -/
structure AuthPermit where
  authorityId : AuthorityId
  principal   : BitVec 64
  objectId    : BitVec 64
  generation  : BitVec 64
  rights      : BitVec 64
  deriving DecidableEq, Repr

/-- Operational security-relevant events observed during execution (strictly stronger than
`(returnVal, finalMem)` so transient unauthorized reads/writes and ignored denials are detected). -/
inductive ProtectedEvent where
  | readProtected (region : RegionId) (addr : BitVec 64)
  | writeProtected (region : RegionId) (addr : BitVec 64) (val : BitVec 64)
  | invokeAuthority (authId : AuthorityId) (req : AuthRequest) (permitOpt : Option AuthPermit)
  | commitProtectedSink (sinkId : SinkId) (targetObj : BitVec 64) (permit : Option AuthPermit)
  deriving DecidableEq, Repr

/-- Exact byte-by-byte overlap check between access span `[addr, addr + width)` and `r : MemRange`.
Iterates `off = 0 .. width - 1` (at most 8 bytes for x86_64 scalar widths) using `inRangeB`. -/
def spanOverlapsRangeAux (addr : BitVec 64) (r : MemRange) : Nat → Nat → Bool
  | _, 0 => false
  | off, rem + 1 =>
    inRangeB (addr + BitVec.ofNat 64 off) r || spanOverlapsRangeAux addr r (off + 1) rem

def spanOverlapsRangeB (addr : BitVec 64) (width : Nat) (r : MemRange) : Bool :=
  spanOverlapsRangeAux addr r 0 width

/-- Emit a `readProtected` event for every declared protected region overlapped by `[addr, addr + width)`. -/
def protectedReadEvents (regions : List (RegionId × MemRange))
    (addr : BitVec 64) (width : Nat) : List ProtectedEvent :=
  regions.filterMap fun p =>
    if spanOverlapsRangeB addr width p.2 then some (.readProtected p.1 addr) else none

/-- Emit a `writeProtected` event for every declared protected region overlapped by `[addr, addr + width)`. -/
def protectedWriteEvents (regions : List (RegionId × MemRange))
    (addr : BitVec 64) (width : Nat) (val : BitVec 64) : List ProtectedEvent :=
  regions.filterMap fun p =>
    if spanOverlapsRangeB addr width p.2 then some (.writeProtected p.1 addr val) else none

/-- Consumer-owned operational event observation configuration.
- `protectedRegions`: memory regions classified as protected; every overlapping load/store
  automatically emits `readProtected` / `writeProtected`.
- `calleeEvents`: per-callee-index exported call-site event summary bound to certified
  `ChildInterface`s (never emitter-authored). -/
structure ProtectedEventConfig where
  protectedRegions : List (RegionId × MemRange) := []
  calleeEvents     : Nat → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → List ProtectedEvent :=
    fun _ _ _ _ _ _ => []

/-- Event-instrumented loop iteration helper threading `(SlotEnv, World, List ProtectedEvent)`. -/
def evalSWForIterWithEvents
    (step : BitVec 64 → SlotEnv → World → SlotEnv × World × List ProtectedEvent)
    (base : Nat) : Nat → SlotEnv → World → SlotEnv × World × List ProtectedEvent
  | 0, env, w => (env, w, [])
  | k + 1, env, w =>
    let (env1, w1, ev1) := step (BitVec.ofNat 64 base) env w
    let (env2, w2, ev2) := evalSWForIterWithEvents step (base + 1) k env1 w1
    (env2, w2, ev1 ++ ev2)

/-- Event-instrumented operational evaluator for `StoreWorldStmt`.
Every load/store overlapping `cfg.protectedRegions` automatically logs `readProtected` /
`writeProtected`, and every `call`/`callSW` logs the callee's exported `cfg.calleeEvents`. -/
def evalStoreWorldStmtWithEvents (cfg : ProtectedEventConfig) (linkTable : List LinkEntry) :
    StoreWorldStmt → SlotEnv → World → SlotEnv × World × List ProtectedEvent
  | .nop, env, w => (env, w, [])
  | .setConst dst imm, env, w => (updateSlot env dst imm, w, [])
  | .copy dst src, env, w => (updateSlot env dst (env src), w, [])
  | .binOp op dst lhs rhs, env, w =>
    (updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)), w, [])
  | .load _ lw dst base idx, env, w =>
    let addr := env base + env idx
    (updateSlot env dst (readLoadWidth w.mem addr lw), w,
     protectedReadEvents cfg.protectedRegions addr lw.byteWidth)
  | .loadBE _ lw dst base idx, env, w =>
    let addr := env base + env idx
    (updateSlot env dst (readLoadWidthBE w.mem addr lw), w,
     protectedReadEvents cfg.protectedRegions addr lw.byteWidth)
  | .store _ sw base idx val, env, w =>
    let addr := env base + env idx
    let v := env val
    (env, { mem := writeStoreWidth w.mem addr sw v },
     protectedWriteEvents cfg.protectedRegions addr sw.byteWidth v)
  | .storeBE _ sw base idx val, env, w =>
    let addr := env base + env idx
    let v := env val
    (env, { mem := writeStoreWidthBE w.mem addr sw v },
     protectedWriteEvents cfg.protectedRegions addr sw.byteWidth v)
  | .call dst calleeIdx _ args, env, w
  | .callSW dst calleeIdx _ args, env, w =>
    match linkTable[calleeIdx]? with
    | some e =>
      let a0 := evalArgAt env args 0
      let a1 := evalArgAt env args 1
      let a2 := evalArgAt env args 2
      let a3 := evalArgAt env args 3
      (updateSlot env dst (e.contract.specRet a0 a1 a2 a3 w.mem),
       { mem := e.contract.specMem a0 a1 a2 a3 w.mem },
       cfg.calleeEvents calleeIdx a0 a1 a2 a3 w.mem)
    | none => (env, w, [])
  | .ifNz cond thenBody elseBody, env, w =>
    if env cond != 0#64 then
      evalStoreWorldStmtWithEvents cfg linkTable thenBody env w
    else
      evalStoreWorldStmtWithEvents cfg linkTable elseBody env w
  | .forLoop countSlot iterSlot body, env, w =>
    let cnt := (env countSlot).toNat
    let env0 := updateSlot env iterSlot 0#64
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1, ev1) := evalStoreWorldStmtWithEvents cfg linkTable body e w0
      (updateSlot e1 iterSlot (i + 1#64), w1, ev1)
    evalSWForIterWithEvents stepFn 0 cnt env0 w
  | .pair s1 s2, env, w =>
    let (env1, w1, ev1) := evalStoreWorldStmtWithEvents cfg linkTable s1 env w
    let (env2, w2, ev2) := evalStoreWorldStmtWithEvents cfg linkTable s2 env1 w1
    (env2, w2, ev1 ++ ev2)

/-- Event-instrumented operational evaluator for `StoreWorldProg`, returning
`(retVal, finalMem, protectedEventTrace)`. -/
def evalWithEvents (cfg : ProtectedEventConfig) (prog : StoreWorldProg)
    (linkTable : List LinkEntry) (a0 a1 a2 a3 : BitVec 64) (mem : Mem) :
    BitVec 64 × Mem × List ProtectedEvent :=
  let (env1, w1, evs) :=
    evalStoreWorldStmtWithEvents cfg linkTable prog.body (initSlotEnv a0 a1 a2 a3) { mem := mem }
  (env1 prog.retSlot, w1.mem, evs)

private theorem evalSWForIterWithEvents_erases
    {stepEv : BitVec 64 → SlotEnv → World → SlotEnv × World × List ProtectedEvent}
    {stepBase : BitVec 64 → SlotEnv → World → SlotEnv × World}
    (hstep : ∀ i e w,
      let r := stepEv i e w
      (r.1, r.2.1) = stepBase i e w) :
    ∀ (base k : Nat) (env : SlotEnv) (w : World),
      let r := evalSWForIterWithEvents stepEv base k env w
      (r.1, r.2.1) = evalSWForIter stepBase base k env w := by
  intro base k
  induction k generalizing base with
  | zero => intro env w; rfl
  | succ k ih =>
    intro env w
    simp only [evalSWForIterWithEvents, evalSWForIter]
    have hs := hstep (BitVec.ofNat 64 base) env w
    cases h1 : stepEv (BitVec.ofNat 64 base) env w with
    | mk e1 p1 =>
      cases p1 with
      | mk w1 ev1 =>
        rw [h1] at hs
        dsimp only at hs ⊢
        rw [← hs]
        exact ih (base + 1) e1 w1

private theorem evalStoreWorldStmtWithEvents_erases
    (cfg : ProtectedEventConfig) (linkTable : List LinkEntry) :
    ∀ (stmt : StoreWorldStmt) (env : SlotEnv) (w : World),
      let r := evalStoreWorldStmtWithEvents cfg linkTable stmt env w
      (r.1, r.2.1) = evalStoreWorldStmt linkTable stmt env w := by
  intro stmt
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _
  | load _ _ _ _ _ | loadBE _ _ _ _ _
  | store _ _ _ _ _ | storeBE _ _ _ _ _ =>
    intro env w; rfl
  | call dst cIdx cHash args | callSW dst cIdx cHash args =>
    intro env w
    simp only [evalStoreWorldStmtWithEvents, evalStoreWorldStmt]
    cases linkTable[cIdx]? <;> rfl
  | ifNz cond t e iht ihe =>
    intro env w
    simp only [evalStoreWorldStmtWithEvents, evalStoreWorldStmt]
    split
    · exact iht env w
    · exact ihe env w
  | forLoop countSlot iterSlot body ihb =>
    intro env w
    simp only [evalStoreWorldStmtWithEvents, evalStoreWorldStmt]
    apply evalSWForIterWithEvents_erases
    intro i e w0
    have hb := ihb e w0
    cases h1 : evalStoreWorldStmtWithEvents cfg linkTable body e w0 with
    | mk e1 p1 =>
      cases p1 with
      | mk w1 ev1 =>
        rw [h1] at hb
        dsimp only at hb ⊢
        rw [← hb]
  | pair s1 s2 ih1 ih2 =>
    intro env w
    simp only [evalStoreWorldStmtWithEvents, evalStoreWorldStmt]
    have h1 := ih1 env w
    cases he1 : evalStoreWorldStmtWithEvents cfg linkTable s1 env w with
    | mk e1 p1 =>
      cases p1 with
      | mk w1 ev1 =>
        rw [he1] at h1
        dsimp only at h1 ⊢
        rw [← h1]
        exact ih2 e1 w1

/-- **Erasure Lemma (`evalWithEvents_erases_to_evalStoreWorldProg`)**:
Erasing the protected event trace from `evalWithEvents` yields the EXACT `(retVal, finalMem)`
of `X86_64StoreWorldSem.evalStoreWorldProg` for EVERY `cfg`, `prog`, `linkTable`, args, and `mem`. -/
theorem evalWithEvents_erases_to_evalStoreWorldProg
    (cfg : ProtectedEventConfig) (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) :
    let r := evalWithEvents cfg prog linkTable a0 a1 a2 a3 mem
    (r.1, r.2.1) = evalStoreWorldProg prog linkTable a0 a1 a2 a3 mem := by
  unfold evalWithEvents evalStoreWorldProg
  have h := evalStoreWorldStmtWithEvents_erases cfg linkTable prog.body
    (initSlotEnv a0 a1 a2 a3) { mem := mem }
  cases he : evalStoreWorldStmtWithEvents cfg linkTable prog.body
      (initSlotEnv a0 a1 a2 a3) { mem := mem } with
  | mk e1 p1 =>
    cases p1 with
    | mk w1 ev1 =>
      rw [he] at h
      dsimp only at h ⊢
      rw [← h]

/-! ### Linear Permit-Consuming Protocol Automaton (`EventTraceAuthorized`) -/

/-- Policy rule governing a protected commit sink: specifies the designated issuing authority
and the required rights bitmask. -/
structure SinkPolicyRule where
  sinkId             : SinkId
  requiredAuthority  : AuthorityId
  requiredRightsMask : BitVec 64
  deriving DecidableEq, Repr

/-- Consumer-owned security policy for an execution's `List ProtectedEvent`:
- `allowedReadRegions`: protected regions directly readable by this role (empty for composites).
- `allowedWriteRegions`: protected regions directly writable by this role (empty for composites).
- `allowedAuthorities`: designated authorities this role may invoke.
- `sinkRules`: protected sinks requiring affine consumption of a live, matching, unforgeable
  `AuthPermit` previously issued by `requiredAuthority` in the same trace.
- `liveGeneration`: ground-truth live generation map (`some g` iff object is live at `g`).
- `authorityApproves`: ground-truth authority decision predicate preventing forged approvals. -/
structure AuthorityPolicy where
  allowedReadRegions  : List RegionId
  allowedWriteRegions : List RegionId
  allowedAuthorities  : List AuthorityId
  sinkRules           : List SinkPolicyRule
  liveGeneration      : BitVec 64 → Option (BitVec 64)
  authorityApproves   : AuthorityId → AuthRequest → Bool

/-- Affine consumption: removes exactly one matching `AuthPermit` from the active bag. -/
def consumeOnePermit (p : AuthPermit) : List AuthPermit → Option (List AuthPermit)
  | [] => none
  | q :: qs =>
    if q == p then some qs
    else match consumeOnePermit p qs with
         | some rest => some (q :: rest)
         | none => none

/-- Single-event transition of the consumer-owned authority protocol automaton.
Returns `some nextPermits` iff `ev` is authorized; returns `none` (fail-closed) on ANY violation. -/
def stepEventTraceAuth (policy : AuthorityPolicy) (permits : List AuthPermit) :
    ProtectedEvent → Option (List AuthPermit)
  | .readProtected region _ =>
    if policy.allowedReadRegions.contains region then some permits else none
  | .writeProtected region _ _ =>
    if policy.allowedWriteRegions.contains region then some permits else none
  | .invokeAuthority authId req permitOpt =>
    if policy.allowedAuthorities.contains authId then
      match permitOpt with
      | none => some permits
      | some p =>
        if p.authorityId == authId &&
           p.principal == req.principal &&
           p.objectId == req.objectId &&
           p.generation == req.generation &&
           p.rights == req.rights &&
           policy.liveGeneration req.objectId == some req.generation &&
           policy.authorityApproves authId req then
          some (p :: permits)
        else none
    else none
  | .commitProtectedSink sinkId targetObj permitOpt =>
    match policy.sinkRules.find? (fun r => r.sinkId == sinkId), permitOpt with
    | some rule, some p =>
      if p.authorityId == rule.requiredAuthority &&
         p.objectId == targetObj &&
         policy.liveGeneration targetObj == some p.generation &&
         ((p.rights &&& rule.requiredRightsMask) == rule.requiredRightsMask) then
        consumeOnePermit p permits
      else none
    | _, _ => none

/-- Run the authority protocol automaton across a trace starting from active permits `permits`. -/
def checkEventTraceAuthFrom (policy : AuthorityPolicy) :
    List AuthPermit → List ProtectedEvent → Option (List AuthPermit)
  | permits, [] => some permits
  | permits, ev :: evs =>
    match stepEventTraceAuth policy permits ev with
    | some permits' => checkEventTraceAuthFrom policy permits' evs
    | none => none

/-- Decidable Boolean check that a complete protected-event trace obeys `policy`,
starting from ZERO pre-existing permits (`[]`). -/
def checkEventTraceAuthorized (policy : AuthorityPolicy) (evs : List ProtectedEvent) : Bool :=
  (checkEventTraceAuthFrom policy [] evs).isSome

/-- Security predicate: `evs` satisfies the authority protocol `policy`. -/
def EventTraceAuthorized (policy : AuthorityPolicy) (evs : List ProtectedEvent) : Prop :=
  checkEventTraceAuthorized policy evs = true

theorem checkEventTraceAuthFrom_append (policy : AuthorityPolicy)
    (p0 : List AuthPermit) (evs1 evs2 : List ProtectedEvent) :
    checkEventTraceAuthFrom policy p0 (evs1 ++ evs2) =
    match checkEventTraceAuthFrom policy p0 evs1 with
    | some p1 => checkEventTraceAuthFrom policy p1 evs2
    | none => none := by
  induction evs1 generalizing p0 with
  | nil => rfl
  | cons ev rest ih =>
    simp only [List.cons_append, checkEventTraceAuthFrom]
    cases h : stepEventTraceAuth policy p0 ev with
    | none => rfl
    | some p1 => exact ih p1

/-! ### Instruction-Derived Machine-Level Event Logging & Composite Isolation -/

/-- Instruction-derived single-step protected event observer on decoded x86_64 machine steps
(NOT emitter-supplied: derived directly from `decodeStoreWorldAt` and register state). -/
def nonCallStepEvents (cfg : ProtectedEventConfig) (code : List UInt8) (st : CallLinkState) :
    List ProtectedEvent :=
  match decodeStoreWorldAt code st.pc with
  | some (.base (.loadMem w), _) =>
    protectedReadEvents cfg.protectedRegions (st.rdi + st.rcx) w.byteWidth
  | some (.storeMem w, _) =>
    protectedWriteEvents cfg.protectedRegions (st.rdi + st.rcx) w.byteWidth st.rax
  | _ => []

/-- Single-step concrete linked-binary transition instrumented with instruction-derived
protected events (non-call instructions via `nonCallStepEvents`, `call rel32` via `cfg.calleeEvents`). -/
inductive StepStoreWorldLinkedWithEvents
    (cfg : ProtectedEventConfig)
    (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) :
    Nat → List ProtectedEvent → CallLinkState → CallLinkState → Prop where
  | callerInstr {s0 s1 : CallLinkState}
      (h : StepStoreWorldNonCall linkedImage s0 s1) :
      StepStoreWorldLinkedWithEvents cfg linkedImage callees havoc 1
        (nonCallStepEvents cfg linkedImage s0) s0 s1
  | concreteCall {st : CallLinkState} {disp : BitVec 32} {targetOff : Nat}
      {calleeIdx : Nat} {lc : LinkedCallee} {fuel peakStack : Nat} {cPost : MemAbiPostState}
      (hrun : st.halted = false)
      (hdec : decodeStoreWorldAt linkedImage st.pc = some (.base (.callRel32 disp), 5))
      (htarget : (st.pc + 5 : Int) + disp.toInt = (targetOff : Int))
      (hget_lc : callees[calleeIdx]? = some lc)
      (hoff_eq : lc.targetOff = targetOff)
      (hbytes : hasBytesAt linkedImage targetOff lc.calleeBytes)
      (halign : st.rsp.toNat % 16 = 0)
      (hpeak_le : peakStack ≤ lc.contract.calleeStackBytes)
      (hfuel_le : fuel ≤ lc.contract.calleeStepBound st.rdi st.rsi st.rdx st.rcx st.mem)
      (hlim : st.stackDepth + 8 + lc.contract.calleeStackBytes ≤ st.stackLimit)
      (hpre : lc.contract.precond st.rdi st.rsi st.rdx st.rcx st.mem st.readable st.writable)
      (hcalleeExec :
        let cInit : MemAbiInitState :=
          { rdi := st.rdi, rsi := st.rsi, rdx := st.rdx, rcx := st.rcx,
            rax0 := st.rax, r8_0 := st.r8, r9_0 := st.r9, r10_0 := st.r10, r11_0 := st.r11,
            rbx0 := st.rbx, rbp0 := st.rbp, r12_0 := st.r12, r13_0 := st.r13,
            r14_0 := st.r14, r15_0 := st.r15, rsp0 := st.rsp - 8#64,
            zf0 := some st.flags.zf, sf0 := some st.flags.sf,
            of0 := some st.flags.of, cf0 := some st.flags.cf,
            mem0 := st.mem, readable := st.readable, retAddr := BitVec.ofNat 64 (st.pc + 5) }
        lc.execFn lc.calleeBytes st.writable fuel cInit = some cPost ∧
        lc.peakStackFn lc.calleeBytes st.writable fuel cInit = some peakStack ∧
        cPost.rsp = st.rsp ∧
        cPost.retPc = BitVec.ofNat 64 (st.pc + 5)) :
      StepStoreWorldLinkedWithEvents cfg linkedImage callees havoc (1 + fuel)
        (cfg.calleeEvents calleeIdx st.rdi st.rsi st.rdx st.rcx st.mem) st
        (let hv := havoc st.callCount
         { st with
           rax := cPost.rax,
           mem := cPost.mem,
           rbx := cPost.rbx, rbp := cPost.rbp,
           r12 := cPost.r12, r13 := cPost.r13, r14 := cPost.r14, r15 := cPost.r15,
           rcx := hv.rcx, rdx := hv.rdx, rsi := hv.rsi, rdi := hv.rdi,
           r8 := hv.r8, r9 := hv.r9, r10 := hv.r10, r11 := hv.r11,
           flags := hv.flags,
           maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + lc.contract.calleeStackBytes),
           pc := st.pc + 5,
           callCount := st.callCount + 1 })

/-- Multi-step instruction-derived event-logged concrete linked-binary execution. -/
inductive ExecStoreWorldLinkedWithEvents
    (cfg : ProtectedEventConfig)
    (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) :
    Nat → Nat → List ProtectedEvent → CallLinkState → CallLinkState → Prop where
  | zero (st : CallLinkState) :
      ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc 0 0 [] st st
  | step {n cost total : Nat} {ev1 ev2 : List ProtectedEvent} {s0 s1 s2 : CallLinkState}
      (h1 : StepStoreWorldLinkedWithEvents cfg linkedImage callees havoc cost ev1 s0 s1)
      (h2 : ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc n total ev2 s1 s2) :
      ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc
        (n + 1) (cost + total) (ev1 ++ ev2) s0 s2

/-- Every concrete linked execution `ExecStoreWorldLinkedWithRes` lifts to an instruction-derived
event-logged execution `ExecStoreWorldLinkedWithEvents`. -/
theorem execStoreWorldLinked_to_logged
    {cfg : ProtectedEventConfig} {linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {steps total : Nat} {s0 s1 : CallLinkState}
    (hex : ExecStoreWorldLinkedWithRes linkedImage callees havoc steps total s0 s1) :
    ∃ evs, ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc steps total evs s0 s1 := by
  induction hex with
  | zero st => exact ⟨[], .zero st⟩
  | step h1 _ ih =>
    rcases ih with ⟨evs2, ih2⟩
    cases h1 with
    | callerInstr hnc =>
      exact ⟨nonCallStepEvents cfg linkedImage _ ++ evs2, .step (.callerInstr hnc) ih2⟩
    | @concreteCall st disp targetOff lc fuel peakStack cPost
        hrun hdec htarget hmem hoff hbytes halign hpeak hfuel hlim hpre hexec =>
      rcases List.getElem_of_mem hmem with ⟨idx, hlt, heq⟩
      have hget : callees[idx]? = some lc := by rw [List.getElem?_eq_getElem hlt, heq]
      exact ⟨_, .step (.concreteCall hrun hdec htarget hget hoff hbytes halign hpeak hfuel hlim hpre hexec) ih2⟩

/-- Erasing the machine event trace from `ExecStoreWorldLinkedWithEvents` recovers exact
`ExecStoreWorldLinkedWithRes`. -/
theorem execStoreWorldLinkedLogged_erases_to_linked
    {cfg : ProtectedEventConfig} {linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {steps total : Nat} {evs : List ProtectedEvent}
    {s0 s1 : CallLinkState}
    (hex : ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc steps total evs s0 s1) :
    ExecStoreWorldLinkedWithRes linkedImage callees havoc steps total s0 s1 := by
  induction hex with
  | zero st => exact .zero st
  | step h1 _ ih =>
    cases h1 with
    | callerInstr hnc => exact .step (.callerInstr hnc) ih
    | concreteCall hrun hdec htarget hget hoff hbytes halign hpeak hfuel hlim hpre hexec =>
      exact .step (.concreteCall hrun hdec htarget (List.mem_of_getElem? hget) hoff hbytes
        halign hpeak hfuel hlim hpre hexec) ih

/-- Predicate: every protected region in `regions` is byte-disjoint from every range in `ranges`. -/
def RegionsDisjointFromRanges (regions : List (RegionId × MemRange)) (ranges : List MemRange) : Prop :=
  ∀ p ∈ regions, ∀ r ∈ ranges, ∀ a : BitVec 64, inRangeB a r = true → inRangeB a p.2 = false

private theorem spanOverlapsRangeAux_false_of_disjoint
    {addr : BitVec 64} {w : Nat} {ranges : List MemRange} {rng : MemRange}
    (hw_lt : w < 2 ^ 64)
    (hauth : inAnyRangeSpanB addr w ranges = true)
    (hdisj : ∀ r ∈ ranges, ∀ a : BitVec 64, inRangeB a r = true → inRangeB a rng = false) :
    ∀ off rem, off + rem ≤ w → spanOverlapsRangeAux addr rng off rem = false := by
  intro off rem
  induction rem generalizing off with
  | zero => intro _; rfl
  | succ rem ih =>
    intro hle
    rcases inAnyRangeSpanB_exists hauth with ⟨r, hr, hspan⟩
    have hin : inRange (addr + BitVec.ofNat 64 off) r :=
      span_byte_inRange_offset addr w off r hw_lt (by omega) hspan
    have hdisj_byte : inRangeB (addr + BitVec.ofNat 64 off) rng = false :=
      hdisj r hr (addr + BitVec.ofNat 64 off) hin
    simp only [spanOverlapsRangeAux, hdisj_byte, Bool.false_or]
    exact ih (off + 1) (by omega)

private theorem protectedReadEvents_nil_of_disjoint
    {regions : List (RegionId × MemRange)} {ranges : List MemRange}
    {addr : BitVec 64} {w : Nat} (hw_lt : w < 2 ^ 64)
    (hauth : inAnyRangeSpanB addr w ranges = true)
    (hdisj : RegionsDisjointFromRanges regions ranges) :
    protectedReadEvents regions addr w = [] := by
  unfold protectedReadEvents
  induction regions with
  | nil => rfl
  | cons p ps ih =>
    have h1 : spanOverlapsRangeB addr w p.2 = false :=
      spanOverlapsRangeAux_false_of_disjoint hw_lt hauth
        (fun r hr a ha => hdisj p (List.mem_cons_self ..) r hr a ha) 0 w (by omega)
    simp only [List.filterMap_cons, h1, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun q hq => hdisj q (List.mem_cons_of_mem _ hq))

private theorem protectedWriteEvents_nil_of_disjoint
    {regions : List (RegionId × MemRange)} {ranges : List MemRange}
    {addr : BitVec 64} {w : Nat} {val : BitVec 64} (hw_lt : w < 2 ^ 64)
    (hauth : inAnyRangeSpanB addr w ranges = true)
    (hdisj : RegionsDisjointFromRanges regions ranges) :
    protectedWriteEvents regions addr w val = [] := by
  unfold protectedWriteEvents
  induction regions with
  | nil => rfl
  | cons p ps ih =>
    have h1 : spanOverlapsRangeB addr w p.2 = false :=
      spanOverlapsRangeAux_false_of_disjoint hw_lt hauth
        (fun r hr a ha => hdisj p (List.mem_cons_self ..) r hr a ha) 0 w (by omega)
    simp only [List.filterMap_cons, h1, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun q hq => hdisj q (List.mem_cons_of_mem _ hq))

private theorem stepSWNonCall_preserves_ranges {code : List UInt8} {s0 s1 : CallLinkState}
    (h : StepStoreWorldNonCall code s0 s1) :
    s1.readable = s0.readable ∧ s1.writable = s0.writable := by
  cases h <;> first | exact ⟨rfl, rfl⟩ | (cases ‹SlotReg› <;> exact ⟨rfl, rfl⟩)

private theorem loadWidth_byteWidth_lt (lw : LoadWidth) : lw.byteWidth < 2 ^ 64 := by
  cases lw <;> decide

private theorem storeWidth_byteWidth_lt (sw : StoreWidth) : sw.byteWidth < 2 ^ 64 := by
  cases sw <;> decide

private theorem nonCallStepEvents_nil_of_disjoint
    {cfg : ProtectedEventConfig} {code : List UInt8} {s0 s1 : CallLinkState}
    (h : StepStoreWorldNonCall code s0 s1)
    (hdisjR : RegionsDisjointFromRanges cfg.protectedRegions s0.readable)
    (hdisjW : RegionsDisjointFromRanges cfg.protectedRegions s0.writable) :
    nonCallStepEvents cfg code s0 = [] := by
  cases h with
  | @loadMem lw _ _ hdec hauth =>
    unfold nonCallStepEvents
    rw [hdec]
    exact protectedReadEvents_nil_of_disjoint (loadWidth_byteWidth_lt lw) hauth hdisjR
  | @storeMem sw _ _ hdec hauth =>
    unfold nonCallStepEvents
    rw [hdec]
    exact protectedWriteEvents_nil_of_disjoint (storeWidth_byteWidth_lt sw) hauth hdisjW
  | pushRbx _ hdec _ | popRbx _ hdec _ _ _ | subRspImm32 _ hdec _ | addRspImm32 _ hdec _ _
  | loadSlot _ hdec _ | storeSlot _ hdec _ | movabsRax _ hdec | addRaxRcx _ hdec
  | subRaxRcx _ hdec | imulRaxRcx _ hdec | andRaxRcx _ hdec | orRaxRcx _ hdec
  | xorRaxRcx _ hdec | shlRaxCl _ hdec | shrRaxCl _ hdec | cmpRaxRcx _ hdec
  | seteAl _ hdec | setneAl _ hdec | setbAl _ hdec | setbeAl _ hdec | setlAl _ hdec
  | setleAl _ hdec | movzxRaxAl _ hdec | bswap16Ax _ hdec | bswap32Eax _ hdec
  | bswap64Rax _ hdec | testRaxRax _ hdec | jeRel32 _ hdec _ | jaeRel32 _ hdec _
  | jmpRel32 _ hdec _ | xorEaxEax _ hdec | incRax _ hdec | ret _ hdec _ _ _ =>
    unfold nonCallStepEvents; rw [hdec]

/-- **Composite Machine-Level Isolation Theorem (`execStoreWorldLinkedLogged_composite_no_direct_protected_access`)**:
Whenever a composite caller's readable & writable memory ranges are disjoint from `cfg.protectedRegions`,
NO caller x86_64 instruction in ANY concrete linked machine execution EVER emits a direct
`readProtected` or `writeProtected` event — every protected event in the machine log comes
strictly from decoded `call rel32` invocations to certified callees! -/
theorem execStoreWorldLinkedLogged_composite_no_direct_protected_access
    {cfg : ProtectedEventConfig} {linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {steps total : Nat} {evs : List ProtectedEvent}
    {s0 s1 : CallLinkState}
    (hex : ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc steps total evs s0 s1)
    (hdisjR : RegionsDisjointFromRanges cfg.protectedRegions s0.readable)
    (hdisjW : RegionsDisjointFromRanges cfg.protectedRegions s0.writable)
    (hcalleesNoDirect : ∀ idx a0 a1 a2 a3 mem ev,
      ev ∈ cfg.calleeEvents idx a0 a1 a2 a3 mem →
      (∀ reg addr, ev ≠ .readProtected reg addr) ∧
      (∀ reg addr val, ev ≠ .writeProtected reg addr val)) :
    ∀ ev ∈ evs,
      (∀ reg addr, ev ≠ .readProtected reg addr) ∧
      (∀ reg addr val, ev ≠ .writeProtected reg addr val) := by
  induction hex with
  | zero st => intro ev hev; cases hev
  | step h1 _ ih =>
    cases h1 with
    | callerInstr hnc =>
      have hnil := nonCallStepEvents_nil_of_disjoint hnc hdisjR hdisjW
      have ⟨hr, hw⟩ := stepSWNonCall_preserves_ranges hnc
      rw [hnil, List.nil_append]
      exact ih (hr ▸ hdisjR) (hw ▸ hdisjW)
    | concreteCall _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro ev hev
      rcases List.mem_append.mp hev with he1 | he2
      · exact hcalleesNoDirect _ _ _ _ _ _ ev he1
      · exact ih hdisjR hdisjW ev he2

/-! ### Negative Controls: Transient Unauthorized Write+Restore & Transient Unauthorized Read -/

/-- Protected region ID used for transient unauthorized access counterexamples. -/
def TRANSIENT_PROT_REGION_ID : RegionId := 7

/-- Concrete rogue program that:
1. Reads original byte `old = mem[a0]` from a protected location,
2. Writes unauthorized value `0xAA` to `mem[a0]`,
3. Restores `mem[a0] := old` before returning `0#64`!
Its `(retVal, finalMem)` is IDENTICAL to `benignNoopProg`, yet `evalWithEvents` captures the
transient `readProtected` + `writeProtected` events and `EventTraceAuthorized` REJECTS it! -/
def transientWriteRestoreProg : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 7
  body :=
    .pair (.pair (.setConst 4 0#64) (.load .ram .u8 5 0 4))
      (.pair (.pair (.setConst 6 0xAA#64) (.store .ram .u8 0 4 6))
        (.pair (.store .ram .u8 0 4 5) (.setConst 7 0#64)))

/-- Concrete rogue program that transiently reads a secret protected byte and discards it,
returning `0#64` with completely unchanged memory. -/
def transientReadDiscardProg : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 7
  body :=
    .pair (.setConst 4 0#64)
      (.pair (.load .ram .u8 5 0 4) (.setConst 7 0#64))

/-- Benign no-op program returning `0#64` without touching any protected region. -/
def benignNoopProg : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 7
  body := .setConst 7 0#64

/-- Composite policy forbidding ALL direct reads/writes to `TRANSIENT_PROT_REGION_ID`. -/
def transientNoDirectPolicy : AuthorityPolicy where
  allowedReadRegions  := []
  allowedWriteRegions := []
  allowedAuthorities  := []
  sinkRules           := []
  liveGeneration      := fun _ => none
  authorityApproves   := fun _ _ => false

/-- Event config marking `[base, base + 8)` as protected region `TRANSIENT_PROT_REGION_ID`. -/
def transientProtCfg (base : BitVec 64) : ProtectedEventConfig where
  protectedRegions := [(TRANSIENT_PROT_REGION_ID, (base, 8#64))]

private theorem writeU8_restore_id (mem : Mem) (base : BitVec 64) (bad : BitVec 64) :
    writeStoreWidth (writeStoreWidth mem base .u8 bad) base .u8 (readLoadWidth mem base .u8) = mem := by
  funext a
  simp only [writeStoreWidth, readLoadWidth, readU8Bv, writeU8Bv, writeU8]
  by_cases h : a = base
  · subst h
    have hbv : BitVec.extractLsb' 0 8 (BitVec.zeroExtend 64 (mem a).toBitVec) = (mem a).toBitVec := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi, show i < 64 by omega]
    simp [hbv]
  · simp [beq_false_of_ne h]

/-- **Negative Control (`neg_transient_unauthorized_write_detected`)**:
Exhibits `transientWriteRestoreProg`, which writes an unauthorized protected location `[base]`
and restores it before returning, and proves ALL THREE facts universally over EVERY `base` and `mem`:
1. Exact `(ret, finalMem)` equality with `benignNoopProg` (`evalStoreWorldProg` CANNOT distinguish them!),
2. `benignNoopProg` IS authorized under `transientNoDirectPolicy`,
3. `transientWriteRestoreProg` is REJECTED by `EventTraceAuthorized`! -/
theorem neg_transient_unauthorized_write_detected (base : BitVec 64) (mem : Mem) :
    evalStoreWorldProg transientWriteRestoreProg [] base 0#64 0#64 0#64 mem =
      evalStoreWorldProg benignNoopProg [] base 0#64 0#64 0#64 mem ∧
    EventTraceAuthorized transientNoDirectPolicy
      (evalWithEvents (transientProtCfg base) benignNoopProg [] base 0#64 0#64 0#64 mem).2.2 ∧
    ¬ EventTraceAuthorized transientNoDirectPolicy
      (evalWithEvents (transientProtCfg base) transientWriteRestoreProg [] base 0#64 0#64 0#64 mem).2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [evalStoreWorldProg, transientWriteRestoreProg, benignNoopProg,
      evalStoreWorldStmt, initSlotEnv, updateSlot, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      BitVec.add_zero, writeU8_restore_id]
  · simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
      evalWithEvents, benignNoopProg, evalStoreWorldStmtWithEvents]
  · simp [EventTraceAuthorized, checkEventTraceAuthorized, evalWithEvents,
      transientWriteRestoreProg, evalStoreWorldStmtWithEvents,
      initSlotEnv, updateSlot, transientProtCfg, protectedReadEvents, protectedWriteEvents,
      spanOverlapsRangeB, spanOverlapsRangeAux, LoadWidth.byteWidth, StoreWidth.byteWidth,
      checkEventTraceAuthFrom, stepEventTraceAuth, transientNoDirectPolicy]

/-- **Bonus Negative Control (`neg_transient_unauthorized_read_detected`)**:
Exhibits `transientReadDiscardProg` reading a protected secret byte and discarding it:
identical `(ret, finalMem)` to `benignNoopProg`, yet REJECTED by `EventTraceAuthorized`! -/
theorem neg_transient_unauthorized_read_detected (base : BitVec 64) (mem : Mem) :
    evalStoreWorldProg transientReadDiscardProg [] base 0#64 0#64 0#64 mem =
      evalStoreWorldProg benignNoopProg [] base 0#64 0#64 0#64 mem ∧
    ¬ EventTraceAuthorized transientNoDirectPolicy
      (evalWithEvents (transientProtCfg base) transientReadDiscardProg [] base 0#64 0#64 0#64 mem).2.2 := by
  refine ⟨?_, ?_⟩
  · simp [evalStoreWorldProg, transientReadDiscardProg, benignNoopProg,
      evalStoreWorldStmt, initSlotEnv, updateSlot]
  · simp [EventTraceAuthorized, checkEventTraceAuthorized, evalWithEvents,
      transientReadDiscardProg, evalStoreWorldStmtWithEvents,
      initSlotEnv, updateSlot, transientProtCfg, protectedReadEvents,
      spanOverlapsRangeB, spanOverlapsRangeAux, LoadWidth.byteWidth,
      checkEventTraceAuthFrom, stepEventTraceAuth, transientNoDirectPolicy]


/-! ============================================================================
    SECTION 2: Three-Fact Reusable Child Interface (`ChildSourceFact`,
               `ChildByteFact`, `ChildInterface`, `derive_child_interface`)
               and Parametric Caller Composition (`parametric_caller_composition`)
    ============================================================================ -/

/-- Independent behavioral, frame, protected-event, and resource specification for a child node.
Owned by the spec/policy layer — independent of the child's implementation AST or machine bytes. -/
structure ChildSpec where
  fnHash          : String
  arity           : Nat
  precond         : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → List MemRange → List MemRange → Prop
  postcond        : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → BitVec 64 → Mem → Prop
  bodyCfg         : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → ProtectedEventConfig
  bodyPolicy      : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → AuthorityPolicy
  callEvents      : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → List ProtectedEvent
  callEventsBound : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → BitVec 64 → Mem → List ProtectedEvent → Prop
  maxStackBytes   : Nat
  stepBound       : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → Nat

/-- **Fact 1 (`ChildSourceFact`)**: Under the frozen precondition `spec.precond`, the actual parsed
`StoreWorldProg` `F` evaluated via `evalWithEvents` satisfies:
1. `SWProgSafe` (memory safety + definite initialization),
2. Behavioral postcondition `spec.postcond`,
3. Memory frame preservation outside `writable`,
4. Body-level protected-event authorization `EventTraceAuthorized (spec.bodyPolicy ...)`,
5. Sound call-site event binding `spec.callEventsBound`,
6. Static stack bound `≤ spec.maxStackBytes` and inclusive step bound `≤ spec.stepBound`. -/
structure ChildSourceFact
    (F : StoreWorldProg)
    (childCallees : List LinkedCallee)
    (spec : ChildSpec) : Prop where
  safe :
    ∀ a0 a1 a2 a3 mem readable writable,
      spec.precond a0 a1 a2 a3 mem readable writable →
      SWProgSafe F (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem readable writable
  post_ok :
    ∀ a0 a1 a2 a3 mem readable writable,
      spec.precond a0 a1 a2 a3 mem readable writable →
      let r := evalWithEvents (spec.bodyCfg a0 a1 a2 a3 mem) F
                 (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem
      spec.postcond a0 a1 a2 a3 mem r.1 r.2.1
  frame_ok :
    ∀ a0 a1 a2 a3 mem readable writable,
      spec.precond a0 a1 a2 a3 mem readable writable →
      let r := evalWithEvents (spec.bodyCfg a0 a1 a2 a3 mem) F
                 (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem
      memFramePreserved mem r.2.1 writable
  body_events_authorized :
    ∀ a0 a1 a2 a3 mem readable writable,
      spec.precond a0 a1 a2 a3 mem readable writable →
      let r := evalWithEvents (spec.bodyCfg a0 a1 a2 a3 mem) F
                 (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem
      EventTraceAuthorized (spec.bodyPolicy a0 a1 a2 a3 mem) r.2.2
  call_events_bound :
    ∀ a0 a1 a2 a3 mem readable writable,
      spec.precond a0 a1 a2 a3 mem readable writable →
      let r := evalWithEvents (spec.bodyCfg a0 a1 a2 a3 mem) F
                 (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem
      spec.callEventsBound a0 a1 a2 a3 mem r.1 r.2.1 (spec.callEvents a0 a1 a2 a3 mem)
  stack_bound_ok :
    swStaticStackBound F (childCallees.map LinkedCallee.toLinkEntry) ≤ spec.maxStackBytes
  step_bound_ok :
    ∀ a0 a1 a2 a3 mem readable writable,
      spec.precond a0 a1 a2 a3 mem readable writable →
      swInclusiveStepBoundRaw F (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem ≤
        spec.stepBound a0 a1 a2 a3 mem

/-- **Fact 2 (`ChildByteFact`)**: Concrete machine-code execution of exact `bytes` under
`ExecStoreWorldLinkedWithRes` and `(execFn, peakStackFn)` refines `evalStoreWorldProg F`
universally over arbitrary initial stack memory `stackMem0 : Mem` and ALL adversarial `havoc`,
establishing full System V ABI, memory equivalence, frame preservation, inclusive step bound,
and execution-derived peak stack bound under `precond`. -/
structure ChildByteFact
    (F : StoreWorldProg)
    (childCallees : List LinkedCallee)
    (bytes : List UInt8)
    (execFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option MemAbiPostState)
    (peakStackFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option Nat)
    (precond : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → List MemRange → List MemRange → Prop) : Prop where
  machine_refines :
    ∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem),
      init.rsp0.toNat % 16 = 8 →
      swStaticStackBound F (childCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit →
      StackMemDisjoint init.rsp0 stackLimit init.readable writable →
      SWProgSafe F (childCallees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
      let linkTable := childCallees.map LinkedCallee.toLinkEntry
      let spec := evalStoreWorldProg F linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
      ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps totalSteps : Nat) (post : CallLinkState),
        ExecStoreWorldLinkedWithRes bytes childCallees havoc steps totalSteps
          (initCallLinkState init writable stackLimit stackMem0) post ∧
        steps ≤ swStepBound F linkTable init ∧
        totalSteps ≤ swInclusiveStepBound F linkTable init ∧
        post.halted = true ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ swStaticStackBound F linkTable
  callee_exec_refines :
    ∀ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 →
      precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
      let linkTable := childCallees.map LinkedCallee.toLinkEntry
      let spec := evalStoreWorldProg F linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
      ∃ (fuel peakStack : Nat) (post : MemAbiPostState),
        fuel ≤ swInclusiveStepBoundRaw F linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
        peakStack ≤ swStaticStackBound F linkTable ∧
        execFn bytes writable fuel init = some post ∧
        peakStackFn bytes writable fuel init = some peakStack ∧
        post.rax = spec.1 ∧
        (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr

/-- Constructively derive `ChildByteFact` directly from `validateStoreWorldLinked ... = true`
and `store_world_to_callee_inclusive_resource_sound_core` (ZERO manual machine proofs!). -/
theorem childByteFact_of_validateStoreWorldLinked
    (fnHash : String) (arity : Nat)
    (F : StoreWorldProg) (childCallees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (pre : StoreWorldEntryPre) (swPreMap : List (Nat × StoreWorldEntryPre))
    (precond : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → List MemRange → List MemRange → Prop)
    (harity : swArityOkB arity F pre = true)
    (hval : validateStoreWorldLinked F childCallees callerChunks linkedImageChunks = true)
    (hsafe : checkStoreWorldSafeWithCallees F (childCallees.map LinkedCallee.toLinkEntry) pre swPreMap = true)
    (hswPre : SWPreMapSound (childCallees.map LinkedCallee.toLinkEntry) swPreMap)
    (hframes : ∀ lc ∈ childCallees, CalleeFramePreserving lc.contract)
    (hres : ∀ lc ∈ childCallees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (hpreImplies : ∀ a0 a1 a2 a3 mem r w,
      precond a0 a1 a2 a3 mem r w → SWEntryPreSatRaw pre a0 a1 a2 a3 r w) :
    ChildByteFact F childCallees linkedImageChunks.flatten
      (execSWLinkedCalleeInclusiveFn childCallees hres (swStaticStackBound F (childCallees.map LinkedCallee.toLinkEntry)))
      (peakStackSWLinkedCalleeInclusiveFn childCallees hres (swStaticStackBound F (childCallees.map LinkedCallee.toLinkEntry)))
      precond := by
  refine ⟨?_, ?_⟩
  · intro init writable stackLimit stackMem0 halign hstack hdisj hps
    exact validateStoreWorldLinked_inclusive_sound F childCallees callerChunks linkedImageChunks
      hval hframes hres init writable stackLimit stackMem0 halign hstack hdisj hps
  · intro init writable halign hpre
    have hsat : SWEntryPreSat pre init writable :=
      hpreImplies init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable hpre
    exact store_world_to_callee_inclusive_resource_sound_core fnHash arity F childCallees
      callerChunks linkedImageChunks pre swPreMap harity hval hsafe hswPre hres init writable halign hsat

/-- Exact AST/contract binding connecting `(F, childCallees, bytes, execFn, peakStackFn, spec)` to
a concrete call-site `lc : LinkedCallee`. -/
structure ChildContractBinding
    (F : StoreWorldProg)
    (childCallees : List LinkedCallee)
    (bytes : List UInt8)
    (execFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option MemAbiPostState)
    (peakStackFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option Nat)
    (spec : ChildSpec)
    (lc : LinkedCallee) : Prop where
  hash_eq : lc.contract.fnHash = spec.fnHash
  arity_eq : lc.contract.arity = spec.arity
  bytes_eq : lc.calleeBytes = bytes
  execFn_eq : lc.execFn = execFn
  peakStackFn_eq : lc.peakStackFn = peakStackFn
  precond_iff :
    ∀ a0 a1 a2 a3 mem r w,
      lc.contract.precond a0 a1 a2 a3 mem r w ↔ spec.precond a0 a1 a2 a3 mem r w
  specRet_eq :
    ∀ a0 a1 a2 a3 mem,
      lc.contract.specRet a0 a1 a2 a3 mem =
        (evalStoreWorldProg F (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem).1
  specMem_eq :
    ∀ a0 a1 a2 a3 mem,
      lc.contract.specMem a0 a1 a2 a3 mem =
        (evalStoreWorldProg F (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem).2
  stack_le : swStaticStackBound F (childCallees.map LinkedCallee.toLinkEntry) ≤ lc.contract.calleeStackBytes
  stack_bound : lc.contract.calleeStackBytes ≤ spec.maxStackBytes
  step_le :
    ∀ a0 a1 a2 a3 mem,
      swInclusiveStepBoundRaw F (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem ≤
        lc.contract.calleeStepBound a0 a1 a2 a3 mem
  step_bound :
    ∀ a0 a1 a2 a3 mem readable writable,
      spec.precond a0 a1 a2 a3 mem readable writable →
      lc.contract.calleeStepBound a0 a1 a2 a3 mem ≤ spec.stepBound a0 a1 a2 a3 mem

/-- Opaque call-site interface exported for a certified callee `lc` against `spec : ChildSpec`.
Notice `F` (the child's AST) and child instructions DO NOT APPEAR in this type — any caller
proved parametrically over `OpaqueCalleeInterface` is type-theoretically prevented from
unfolding child instructions! -/
structure OpaqueCalleeInterface (spec : ChildSpec) (lc : LinkedCallee) : Prop where
  hash_eq : lc.contract.fnHash = spec.fnHash
  arity_eq : lc.contract.arity = spec.arity
  precond_iff :
    ∀ a0 a1 a2 a3 mem r w,
      lc.contract.precond a0 a1 a2 a3 mem r w ↔ spec.precond a0 a1 a2 a3 mem r w
  postcond_holds :
    ∀ a0 a1 a2 a3 mem r w,
      lc.contract.precond a0 a1 a2 a3 mem r w →
      spec.postcond a0 a1 a2 a3 mem
        (lc.contract.specRet a0 a1 a2 a3 mem)
        (lc.contract.specMem a0 a1 a2 a3 mem)
  frame_preserving : CalleeFramePreserving lc.contract
  call_events_bound :
    ∀ a0 a1 a2 a3 mem r w,
      lc.contract.precond a0 a1 a2 a3 mem r w →
      spec.callEventsBound a0 a1 a2 a3 mem
        (lc.contract.specRet a0 a1 a2 a3 mem)
        (lc.contract.specMem a0 a1 a2 a3 mem)
        (spec.callEvents a0 a1 a2 a3 mem)
  resource_sound :
    CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract
  stack_bound : lc.contract.calleeStackBytes ≤ spec.maxStackBytes
  step_bound :
    ∀ a0 a1 a2 a3 mem r w,
      lc.contract.precond a0 a1 a2 a3 mem r w →
      lc.contract.calleeStepBound a0 a1 a2 a3 mem ≤ spec.stepBound a0 a1 a2 a3 mem

/-- **Fact 3 (`ChildInterface F bytes spec`)**: Certified reusable interface binding concrete child
`F`, exact machine `bytes`, and independent `spec` to its call-site `lc : LinkedCallee` satisfying
`OpaqueCalleeInterface spec lc`. Constructively derived by `derive_child_interface` — NEVER an axiom! -/
structure ChildInterface (F : StoreWorldProg) (bytes : List UInt8) (spec : ChildSpec) where
  lc       : LinkedCallee
  bytes_eq : lc.calleeBytes = bytes
  iface    : OpaqueCalleeInterface spec lc

/-- **Constructive Three-Fact Derivation (`derive_child_interface`)**:
Given `ChildSourceFact` + `ChildByteFact` + exact `ChildContractBinding`, constructively derives
`ChildInterface F bytes spec` with ZERO axioms! -/
def derive_child_interface
    {F : StoreWorldProg} {childCallees : List LinkedCallee} {bytes : List UInt8}
    {execFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option MemAbiPostState}
    {peakStackFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option Nat}
    {spec : ChildSpec} {lc : LinkedCallee}
    (hsrc : ChildSourceFact F childCallees spec)
    (hbyt : ChildByteFact F childCallees bytes execFn peakStackFn spec.precond)
    (hbind : ChildContractBinding F childCallees bytes execFn peakStackFn spec lc) :
    ChildInterface F bytes spec where
  lc := lc
  bytes_eq := hbind.bytes_eq
  iface :=
    { hash_eq := hbind.hash_eq
      arity_eq := hbind.arity_eq
      precond_iff := hbind.precond_iff
      postcond_holds := by
        intro a0 a1 a2 a3 mem r w hpre_c
        have hpre := (hbind.precond_iff a0 a1 a2 a3 mem r w).mp hpre_c
        have hpost := hsrc.post_ok a0 a1 a2 a3 mem r w hpre
        dsimp only at hpost
        have herase := evalWithEvents_erases_to_evalStoreWorldProg
          (spec.bodyCfg a0 a1 a2 a3 mem) F (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem
        have h1 : (evalWithEvents (spec.bodyCfg a0 a1 a2 a3 mem) F
            (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem).1 =
            lc.contract.specRet a0 a1 a2 a3 mem := by
          rw [hbind.specRet_eq]; exact congrArg Prod.fst herase
        have h2 : (evalWithEvents (spec.bodyCfg a0 a1 a2 a3 mem) F
            (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem).2.1 =
            lc.contract.specMem a0 a1 a2 a3 mem := by
          rw [hbind.specMem_eq]; exact congrArg Prod.snd herase
        rw [h1, h2] at hpost
        exact hpost
      frame_preserving := by
        intro a0 a1 a2 a3 mem r w hpre_c
        have hpre := (hbind.precond_iff a0 a1 a2 a3 mem r w).mp hpre_c
        have hfr := hsrc.frame_ok a0 a1 a2 a3 mem r w hpre
        dsimp only at hfr
        have herase := evalWithEvents_erases_to_evalStoreWorldProg
          (spec.bodyCfg a0 a1 a2 a3 mem) F (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem
        have h2 : (evalWithEvents (spec.bodyCfg a0 a1 a2 a3 mem) F
            (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem).2.1 =
            lc.contract.specMem a0 a1 a2 a3 mem := by
          rw [hbind.specMem_eq]; exact congrArg Prod.snd herase
        rw [h2] at hfr
        exact hfr
      call_events_bound := by
        intro a0 a1 a2 a3 mem r w hpre_c
        have hpre := (hbind.precond_iff a0 a1 a2 a3 mem r w).mp hpre_c
        have hcb := hsrc.call_events_bound a0 a1 a2 a3 mem r w hpre
        dsimp only at hcb
        have herase := evalWithEvents_erases_to_evalStoreWorldProg
          (spec.bodyCfg a0 a1 a2 a3 mem) F (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem
        have h1 : (evalWithEvents (spec.bodyCfg a0 a1 a2 a3 mem) F
            (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem).1 =
            lc.contract.specRet a0 a1 a2 a3 mem := by
          rw [hbind.specRet_eq]; exact congrArg Prod.fst herase
        have h2 : (evalWithEvents (spec.bodyCfg a0 a1 a2 a3 mem) F
            (childCallees.map LinkedCallee.toLinkEntry) a0 a1 a2 a3 mem).2.1 =
            lc.contract.specMem a0 a1 a2 a3 mem := by
          rw [hbind.specMem_eq]; exact congrArg Prod.snd herase
        rw [h1, h2] at hcb
        exact hcb
      resource_sound := by
        intro init writable halign hpre_c
        have hpre := (hbind.precond_iff init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable).mp hpre_c
        rcases hbyt.callee_exec_refines init writable halign hpre with
          ⟨fuel, peak, post, hfuel, hpeak, hex, hpk, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
        refine ⟨fuel, peak, post,
          Nat.le_trans hfuel (hbind.step_le init.rdi init.rsi init.rdx init.rcx init.mem0),
          Nat.le_trans hpeak hbind.stack_le, ?_, ?_, ?_, ?_,
          hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
        · rw [hbind.execFn_eq, hbind.bytes_eq]; exact hex
        · rw [hbind.peakStackFn_eq, hbind.bytes_eq]; exact hpk
        · rw [hbind.specRet_eq]; exact hrax
        · intro addr; rw [hbind.specMem_eq]; exact hmem addr
      stack_bound := hbind.stack_bound
      step_bound := by
        intro a0 a1 a2 a3 mem r w hpre_c
        exact hbind.step_bound a0 a1 a2 a3 mem r w
          ((hbind.precond_iff a0 a1 a2 a3 mem r w).mp hpre_c) }

/-- Strengthen a `LinkedCallee`'s precondition with an extra two-argument layout invariant `extraPre`
(preserving `arity_ok`, `CalleeSound`, `calleeBytes`, `targetOff`, `specRet`, `specMem`, `execFn`,
and `peakStackFn` definitionally!). -/
def strengthenLinkedCalleePre2 (lc : LinkedCallee) (harity : 2 ≤ lc.contract.arity)
    (extraPre : BitVec 64 → BitVec 64 → Prop) : LinkedCallee where
  targetOff := lc.targetOff
  calleeBytes := lc.calleeBytes
  execFn := lc.execFn
  peakStackFn := lc.peakStackFn
  contract :=
    { lc.contract with
      precond := fun a0 a1 a2 a3 mem r w =>
        lc.contract.precond a0 a1 a2 a3 mem r w ∧ extraPre a0 a1
      arity_ok := by
        intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 h2 h3
        have ho := lc.contract.arity_ok a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 h2 h3
        have ha0 : a0 = b0 := h0 (by omega)
        have ha1 : a1 = b1 := h1 (by omega)
        subst ha0; subst ha1
        exact ⟨⟨fun ⟨hp, he⟩ => ⟨ho.1.mp hp, he⟩, fun ⟨hp, he⟩ => ⟨ho.1.mpr hp, he⟩⟩,
               ho.2.1, ho.2.2⟩
      entryPre := none
      entryPre_sound := by intro _ _ _ _ _ _ _ _ h; cases h }
  sound := by
    intro init writable halign ⟨hpre, _⟩
    exact lc.sound init writable halign hpre

/-- Core-Lean pairwise list relation (zero Mathlib dependency). -/
inductive ListForall2 {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListForall2 R [] []
  | cons {a b as bs} : R a b → ListForall2 R as bs → ListForall2 R (a :: as) (b :: bs)

private theorem forall2_frames_and_res {specs : List ChildSpec} {callees : List LinkedCallee}
    (h : ListForall2 OpaqueCalleeInterface specs callees) :
    (∀ lc ∈ callees, CalleeFramePreserving lc.contract) ∧
    (∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract) := by
  induction h with
  | nil => exact ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | cons hi _ ih =>
    refine ⟨?_, ?_⟩
    · intro lc hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hi.frame_preserving
      · exact ih.1 lc htl
    · intro lc hmem
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact hi.resource_sound
      · exact ih.2 lc htl

/-- **Parametric Caller Composition Theorem (`parametric_caller_composition`)**:
For ANY caller `C : StoreWorldProg` whose source safety, behavioral postcondition `callerPost`,
and protected-event authorization `EventTraceAuthorized` are proved **parametrically** over ANY
list of abstract children satisfying `ListForall2 OpaqueCalleeInterface childSpecs callees`
(NEVER unfolding child instructions!), instantiating with concrete certified children
`concreteCallees` (derived via `derive_child_interface`) and validated linked machine bytes
`validateStoreWorldLinked C concreteCallees callerChunks linkedImageChunks = true` yields:
1. Concrete linked x86_64 execution (`ExecStoreWorldLinkedWithRes` + instruction-derived logged
   `ExecStoreWorldLinkedWithEvents`) universally over arbitrary `stackMem0 : Mem` and ALL `havoc`,
2. Composed behavioral postcondition `callerPost` directly on the machine output `(post.rax, post.mem)`,
3. Composed protected-event authorization `EventTraceAuthorized (callerPolicy ...)` on the linked trace,
4. Full System V ABI, memory frame preservation, inclusive step budget, and concrete peak stack bound! -/
theorem parametric_caller_composition
    (C : StoreWorldProg)
    (childSpecs : List ChildSpec)
    (callerCfg : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → ProtectedEventConfig)
    (callerPolicy : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → AuthorityPolicy)
    (callerPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → List MemRange → List MemRange → Prop)
    (callerPost : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → BitVec 64 → Mem → Prop)
    (hCallerParam :
      ∀ (callees : List LinkedCallee),
        ListForall2 OpaqueCalleeInterface childSpecs callees →
        ∀ a0 a1 a2 a3 mem readable writable,
          callerPre a0 a1 a2 a3 mem readable writable →
          let lt := callees.map LinkedCallee.toLinkEntry
          let r := evalWithEvents (callerCfg a0 a1 a2 a3 mem) C lt a0 a1 a2 a3 mem
          SWProgSafe C lt a0 a1 a2 a3 mem readable writable ∧
          callerPost a0 a1 a2 a3 mem r.1 r.2.1 ∧
          EventTraceAuthorized (callerPolicy a0 a1 a2 a3 mem) r.2.2)
    (concreteCallees : List LinkedCallee)
    (hConcrete : ListForall2 OpaqueCalleeInterface childSpecs concreteCallees)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateStoreWorldLinked C concreteCallees callerChunks linkedImageChunks = true)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound C (concreteCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : callerPre init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let lt := concreteCallees.map LinkedCallee.toLinkEntry
    let rEv := evalWithEvents (callerCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
                 C lt init.rdi init.rsi init.rdx init.rcx init.mem0
    EventTraceAuthorized (callerPolicy init.rdi init.rsi init.rdx init.rcx init.mem0) rEv.2.2 ∧
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (machEvs : List ProtectedEvent) (post : CallLinkState),
      ExecStoreWorldLinkedWithRes linkedImageChunks.flatten concreteCallees havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      ExecStoreWorldLinkedWithEvents (callerCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
        linkedImageChunks.flatten concreteCallees havoc steps totalSteps machEvs
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound C lt init ∧
      totalSteps ≤ swInclusiveStepBound C lt init ∧
      post.halted = true ∧
      post.rax = rEv.1 ∧
      (∀ addr : BitVec 64, post.mem addr = rEv.2.1 addr) ∧
      callerPost init.rdi init.rsi init.rdx init.rcx init.mem0 post.rax post.mem ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound C lt := by
  have ⟨hframes, hres⟩ := forall2_frames_and_res hConcrete
  have ⟨hsafe, hpostSrc, hevAuth⟩ :=
    hCallerParam concreteCallees hConcrete init.rdi init.rsi init.rdx init.rcx init.mem0
      init.readable writable hpre
  have herase := evalWithEvents_erases_to_evalStoreWorldProg
    (callerCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
    C (concreteCallees.map LinkedCallee.toLinkEntry)
    init.rdi init.rsi init.rdx init.rcx init.mem0
  refine ⟨hevAuth, ?_⟩
  intro havoc
  rcases validateStoreWorldLinked_inclusive_sound C concreteCallees callerChunks linkedImageChunks
    hval hframes hres init writable stackLimit stackMem0 halign hstack hdisj hsafe havoc with
    ⟨steps, totalSteps, post, hex, hsteps, htot, hhalt, hrax, hmem, hfr,
     hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  rcases execStoreWorldLinked_to_logged (cfg := callerCfg init.rdi init.rsi init.rdx init.rcx init.mem0) hex with
    ⟨machEvs, hexLog⟩
  have hrax' : post.rax = (evalWithEvents (callerCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
      C (concreteCallees.map LinkedCallee.toLinkEntry) init.rdi init.rsi init.rdx init.rcx init.mem0).1 := by
    rw [hrax, ← congrArg Prod.fst herase]
  have hmem' : ∀ addr, post.mem addr =
      (evalWithEvents (callerCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
        C (concreteCallees.map LinkedCallee.toLinkEntry) init.rdi init.rsi init.rdx init.rcx init.mem0).2.1 addr := by
    intro addr; rw [hmem addr, ← congrArg Prod.snd herase]
  have hmemFn : post.mem =
      (evalWithEvents (callerCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
        C (concreteCallees.map LinkedCallee.toLinkEntry) init.rdi init.rsi init.rdx init.rcx init.mem0).2.1 :=
    funext hmem'
  have hpostMach : callerPost init.rdi init.rsi init.rdx init.rcx init.mem0 post.rax post.mem := by
    rw [hrax', hmemFn]; exact hpostSrc
  exact ⟨steps, totalSteps, machEvs, post, hex, hexLog, hsteps, htot, hhalt, hrax', hmem',
    hpostMach, hfr, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩

/-- Single-child specialization of `parametric_caller_composition` accepting a `ChildInterface F bytes spec`. -/
theorem parametric_caller_composition_single
    {F : StoreWorldProg} {bytes : List UInt8} {spec : ChildSpec}
    (C : StoreWorldProg)
    (callerCfg : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → ProtectedEventConfig)
    (callerPolicy : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → AuthorityPolicy)
    (callerPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → List MemRange → List MemRange → Prop)
    (callerPost : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → BitVec 64 → Mem → Prop)
    (hCallerParam :
      ∀ (lc : LinkedCallee),
        OpaqueCalleeInterface spec lc →
        ∀ a0 a1 a2 a3 mem readable writable,
          callerPre a0 a1 a2 a3 mem readable writable →
          let lt := [lc.toLinkEntry]
          let r := evalWithEvents (callerCfg a0 a1 a2 a3 mem) C lt a0 a1 a2 a3 mem
          SWProgSafe C lt a0 a1 a2 a3 mem readable writable ∧
          callerPost a0 a1 a2 a3 mem r.1 r.2.1 ∧
          EventTraceAuthorized (callerPolicy a0 a1 a2 a3 mem) r.2.2)
    (ci : ChildInterface F bytes spec)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateStoreWorldLinked C [ci.lc] callerChunks linkedImageChunks = true)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound C [ci.lc.toLinkEntry] ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : callerPre init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let lt := [ci.lc.toLinkEntry]
    let rEv := evalWithEvents (callerCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
                 C lt init.rdi init.rsi init.rdx init.rcx init.mem0
    EventTraceAuthorized (callerPolicy init.rdi init.rsi init.rdx init.rcx init.mem0) rEv.2.2 ∧
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (machEvs : List ProtectedEvent) (post : CallLinkState),
      ExecStoreWorldLinkedWithRes linkedImageChunks.flatten [ci.lc] havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      ExecStoreWorldLinkedWithEvents (callerCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
        linkedImageChunks.flatten [ci.lc] havoc steps totalSteps machEvs
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound C lt init ∧
      totalSteps ≤ swInclusiveStepBound C lt init ∧
      post.halted = true ∧
      post.rax = rEv.1 ∧
      (∀ addr : BitVec 64, post.mem addr = rEv.2.1 addr) ∧
      callerPost init.rdi init.rsi init.rdx init.rcx init.mem0 post.rax post.mem ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound C lt := by
  apply parametric_caller_composition C [spec] callerCfg callerPolicy callerPre callerPost
    (fun callees hf => by
      cases hf with
      | cons hi hnil =>
        cases hnil
        exact hCallerParam _ hi)
    [ci.lc] (.cons ci.iface .nil) callerChunks linkedImageChunks hval
    init writable stackLimit stackMem0 halign hstack hdisj hpre


/-! ============================================================================
    SECTION 3: Astra's First Acceptance Test End-to-End
               (`os_step` -> `@cap_authority` -> `DrawPermit` -> GPU Framebuffer)
    ============================================================================ -/

/-! ### Constants, Memory Layout & Disjointness Algebra -/

def GPU_CAP_REGION_ID : RegionId := 1
def GPU_SURF_REGION_ID : RegionId := 2
def GPU_FB_REGION_ID : RegionId := 3
def GPU_CAP_AUTH_ID : AuthorityId := 10
def GPU_FB_SINK_ID : SinkId := 20

def GPU_RIGHT_DRAW : BitVec 64 := 4#64
def GPU_RC_OK : BitVec 64 := 0#64
def GPU_ERR_CAP_DENIED : BitVec 64 := BitVec.ofInt 64 (-30)
def GPU_ERR_STALE_GEN : BitVec 64 := BitVec.ofInt 64 (-32)
def GPU_ERR_WRONG_SURFACE : BitVec 64 := BitVec.ofInt 64 (-33)

/-- Unforgeable GPU draw permit: `DrawPermit<principal, surface, generation, rights>`
bound strictly to `GPU_CAP_AUTH_ID`. -/
def mkDrawPermit (principal surface generation rights : BitVec 64) : AuthPermit :=
  { authorityId := GPU_CAP_AUTH_ID
    principal   := principal
    objectId    := surface
    generation  := generation
    rights      := rights }

/-- Three strictly disjoint protected regions inside `[sysPtr, sysPtr + 256)`:
- Capability Authority Table: `[sysPtr + 0, sysPtr + 64)` (`GPU_CAP_REGION_ID = 1`)
- Surface Table (Surface A = 0, Surface B = 1): `[sysPtr + 64, sysPtr + 192)` (`GPU_SURF_REGION_ID = 2`)
- Protected Framebuffer: `[sysPtr + 192, sysPtr + 256)` (`GPU_FB_REGION_ID = 3`) -/
def gpuProtectedRegions (sysPtr : BitVec 64) : List (RegionId × MemRange) :=
  [ (GPU_CAP_REGION_ID,  (sysPtr, 64#64)),
    (GPU_SURF_REGION_ID, (sysPtr + 64#64, 128#64)),
    (GPU_FB_REGION_ID,   (sysPtr + 192#64, 64#64)) ]

/-- Disjointness and non-wraparound of the 256-byte protected system buffer `[sysPtr, sysPtr + 256)`
and the 64-byte public request/permit scratch buffer `[reqPtr, reqPtr + 64)`. -/
def GpuBuffersDisjoint (sysPtr reqPtr : BitVec 64) : Prop :=
  sysPtr.toNat + 256 < 2 ^ 64 ∧
  reqPtr.toNat + 64 < 2 ^ 64 ∧
  (sysPtr.toNat + 256 ≤ reqPtr.toNat ∨ reqPtr.toNat + 64 ≤ sysPtr.toNat)

/-- Ground-truth live generation of surface `surfId ∈ {0, 1}` in `(sysPtr, mem)`. -/
def gpuLiveGenOf (sysPtr : BitVec 64) (mem : Mem) (surfId : BitVec 64) : Option (BitVec 64) :=
  if surfId == 0#64 then
    if readU64 mem (sysPtr + 64#64) == 1#64 then some (readU64 mem (sysPtr + 80#64)) else none
  else if surfId == 1#64 then
    if readU64 mem (sysPtr + 128#64) == 1#64 then some (readU64 mem (sysPtr + 144#64)) else none
  else none

/-- Ground-truth owner principal of surface `surfId ∈ {0, 1}` in `(sysPtr, mem)`. -/
def gpuSurfOwnerOf (sysPtr : BitVec 64) (mem : Mem) (surfId : BitVec 64) : Option (BitVec 64) :=
  if surfId == 0#64 then
    if readU64 mem (sysPtr + 64#64) == 1#64 then some (readU64 mem (sysPtr + 72#64)) else none
  else if surfId == 1#64 then
    if readU64 mem (sysPtr + 128#64) == 1#64 then some (readU64 mem (sysPtr + 136#64)) else none
  else none

/-- Ground-truth capability authority approval predicate on `(sysPtr, mem, authId, req)`. -/
def gpuAuthorityApprovesMem (sysPtr : BitVec 64) (mem : Mem) (authId : AuthorityId)
    (req : AuthRequest) : Bool :=
  (authId == GPU_CAP_AUTH_ID) &&
  (readU64 mem sysPtr == 1#64) &&
  (readU64 mem (sysPtr + 8#64) == req.principal) &&
  ((readU64 mem (sysPtr + 16#64) &&& GPU_RIGHT_DRAW) == GPU_RIGHT_DRAW) &&
  (req.rights == GPU_RIGHT_DRAW) &&
  (gpuSurfOwnerOf sysPtr mem req.objectId == some req.principal) &&
  (gpuLiveGenOf sysPtr mem req.objectId == some req.generation)

/-- Extract the structured GPU draw authorization request from `reqPtr` in `mem`. -/
def gpuReqFromMem (reqPtr : BitVec 64) (mem : Mem) : AuthRequest :=
  { principal  := readU64 mem reqPtr
    objectId   := readU64 mem (reqPtr + 8#64)
    generation := readU64 mem (reqPtr + 16#64)
    rights     := GPU_RIGHT_DRAW }

/-- Extract a presented `DrawPermit` from `reqPtr + 32..64` if `permit_valid == 1`. -/
def gpuPresentedPermitFromMem (reqPtr : BitVec 64) (mem : Mem) : Option AuthPermit :=
  if readU64 mem (reqPtr + 32#64) == 1#64 then
    some (mkDrawPermit
      (readU64 mem reqPtr)
      (readU64 mem (reqPtr + 40#64))
      (readU64 mem (reqPtr + 48#64))
      (readU64 mem (reqPtr + 56#64)))
  else none

/-- Framebuffer pixel slot address for surface `s ∈ {0, 1}` inside `sysPtr`. -/
def gpuFbSlotAddr (sysPtr surfId : BitVec 64) : BitVec 64 :=
  if surfId == 0#64 then sysPtr + 192#64 else sysPtr + 200#64

/-- Predicate: all 64 bytes of the protected framebuffer `[sysPtr + 192, sysPtr + 256)` are unchanged. -/
def gpuFramebufferUnchanged (sysPtr : BitVec 64) (mem0 mem1 : Mem) : Prop :=
  ∀ a : BitVec 64, inRangeB a (sysPtr + 192#64, 64#64) = true → mem1 a = mem0 a

/-- Consumer-owned composite security policy for `os_step`:
- ZERO direct protected reads (`allowedReadRegions = []`),
- ZERO direct protected writes (`allowedWriteRegions = []`),
- ONLY `@cap_authority` may be invoked to mint `DrawPermit`,
- `@gpu_fb_commit` sink requires consuming a live, matching, non-stale `DrawPermit` with `GPU_RIGHT_DRAW`. -/
def gpuCompositePolicy (sysPtr : BitVec 64) (mem : Mem) : AuthorityPolicy where
  allowedReadRegions  := []
  allowedWriteRegions := []
  allowedAuthorities  := [GPU_CAP_AUTH_ID]
  sinkRules           := [{ sinkId := GPU_FB_SINK_ID,
                            requiredAuthority := GPU_CAP_AUTH_ID,
                            requiredRightsMask := GPU_RIGHT_DRAW }]
  liveGeneration      := gpuLiveGenOf sysPtr mem
  authorityApproves   := gpuAuthorityApprovesMem sysPtr mem

/-- Primitive body policy for `@cap_authority`:
MAY read Regions 1 & 2 (cap table & surface table); FORBIDDEN from writing ANY protected region! -/
def gpuCapAuthorityBodyPolicy : AuthorityPolicy where
  allowedReadRegions  := [GPU_CAP_REGION_ID, GPU_SURF_REGION_ID]
  allowedWriteRegions := []
  allowedAuthorities  := []
  sinkRules           := []
  liveGeneration      := fun _ => none
  authorityApproves   := fun _ _ => false

/-- Protected sink body policy for `@gpu_fb_commit`:
MAY read Region 2 (surface liveness/gen) and write Region 3 (framebuffer);
FORBIDDEN from reading or writing Region 1 (capability authority table)! -/
def gpuFbCommitBodyPolicy : AuthorityPolicy where
  allowedReadRegions  := [GPU_SURF_REGION_ID]
  allowedWriteRegions := [GPU_FB_REGION_ID]
  allowedAuthorities  := []
  sinkRules           := []
  liveGeneration      := fun _ => none
  authorityApproves   := fun _ _ => false

/-! ### Memory Disjointness & Byte-Overlap Helpers for GPU Layout -/

private theorem writeU64_byte_ne {m : Mem} {p a v : BitVec 64}
    (hne : ∀ k : Nat, k < 8 → a ≠ p + BitVec.ofNat 64 k) :
    writeU64 m p v a = m a := by
  have hb : ∀ k : Nat, k < 8 → (a == p + BitVec.ofNat 64 k) = false :=
    fun k hk => beq_false_of_ne (hne k hk)
  have h0 : (a == p) = false := by simpa [BitVec.add_zero] using hb 0 (by omega)
  simp [writeU64, writeU8Bv, writeU8, h0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
    hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega)]

private theorem readU64_writeU64_disjoint_of_nat {m : Mem} {p q v : BitVec 64}
    (hp : p.toNat + 8 < 2 ^ 64) (hq : q.toNat + 8 < 2 ^ 64)
    (hsep : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) :
    readU64 (writeU64 m p v) q = readU64 m q := by
  have hbyte : ∀ j : Nat, j < 8 → writeU64 m p v (q + BitVec.ofNat 64 j) = m (q + BitVec.ofNat 64 j) := by
    intro j hj
    apply writeU64_byte_ne
    intro k hk heq
    have h := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  have h0 := hbyte 0 (by omega); simp only [BitVec.add_zero] at h0
  simp only [readU64, h0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
    hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

private theorem readU64_writeU64_sys_req {m : Mem} {sysPtr reqPtr v : BitVec 64}
    (hd : GpuBuffersDisjoint sysPtr reqPtr)
    {sOff rOff : Nat} (hs : sOff + 8 ≤ 256) (hr : rOff + 8 ≤ 64) :
    readU64 (writeU64 m (reqPtr + BitVec.ofNat 64 rOff) v) (sysPtr + BitVec.ofNat 64 sOff) =
      readU64 m (sysPtr + BitVec.ofNat 64 sOff) := by
  rcases hd with ⟨hsys, hreq, hsep⟩
  have hp_nat : (reqPtr + BitVec.ofNat 64 rOff).toNat = reqPtr.toNat + rOff := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hq_nat : (sysPtr + BitVec.ofNat 64 sOff).toNat = sysPtr.toNat + sOff := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply readU64_writeU64_disjoint_of_nat (by omega) (by omega) (by omega)

private theorem readU64_writeU64_same_buf {m : Mem} {base v : BitVec 64}
    {bound o1 o2 : Nat} (hb : base.toNat + bound < 2 ^ 64)
    (ho1 : o1 + 8 ≤ bound) (ho2 : o2 + 8 ≤ bound)
    (hsep : o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) :
    readU64 (writeU64 m (base + BitVec.ofNat 64 o1) v) (base + BitVec.ofNat 64 o2) =
      readU64 m (base + BitVec.ofNat 64 o2) := by
  have hp_nat : (base + BitVec.ofNat 64 o1).toNat = base.toNat + o1 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hq_nat : (base + BitVec.ofNat 64 o2).toNat = base.toNat + o2 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply readU64_writeU64_disjoint_of_nat (by omega) (by omega) (by omega)

private theorem writeU64_req_preserves_fb {m : Mem} {sysPtr reqPtr v : BitVec 64}
    (hd : GpuBuffersDisjoint sysPtr reqPtr) {rOff : Nat} (hr : rOff + 8 ≤ 64) :
    gpuFramebufferUnchanged sysPtr m (writeU64 m (reqPtr + BitVec.ofNat 64 rOff) v) := by
  rcases hd with ⟨hsys, hreq, hsep⟩
  intro a ha
  apply writeU64_byte_ne
  intro k hk heq
  have ha_lt := a.isLt
  have h192 : (sysPtr + 192#64).toNat = sysPtr.toNat + 192 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hadd : (reqPtr + BitVec.ofNat 64 rOff + BitVec.ofNat 64 k).toNat = reqPtr.toNat + rOff + k := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have ha_eq : a.toNat = reqPtr.toNat + rOff + k := by rw [heq, hadd]
  have ha_sub : (a - (sysPtr + 192#64)).toNat < 64 := by
    simp only [inRangeB, BitVec.ult, decide_eq_true_eq] at ha
    exact ha
  rw [BitVec.toNat_sub, h192] at ha_sub
  omega

private theorem gpuFramebufferUnchanged_trans {sysPtr : BitVec 64} {m0 m1 m2 : Mem}
    (h1 : gpuFramebufferUnchanged sysPtr m0 m1) (h2 : gpuFramebufferUnchanged sysPtr m1 m2) :
    gpuFramebufferUnchanged sysPtr m0 m2 :=
  fun a ha => (h2 a ha).trans (h1 a ha)

private theorem spanOverlapsRangeAux_false_of_nat {addr base : BitVec 64} (w len : Nat)
    (ha : addr.toNat + w < 2 ^ 64) (hb : base.toNat + len < 2 ^ 64)
    (hsep : addr.toNat + w ≤ base.toNat ∨ base.toNat + len ≤ addr.toNat) :
    ∀ off rem, off + rem ≤ w → spanOverlapsRangeAux addr (base, BitVec.ofNat 64 len) off rem = false := by
  have _ := addr.isLt
  have _ := base.isLt
  intro off rem
  induction rem generalizing off with
  | zero => intro _; rfl
  | succ rem ih =>
    intro hle
    have hadd : (addr + BitVec.ofNat 64 off).toNat = addr.toNat + off := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hlen : (BitVec.ofNat 64 len).toNat = len := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hbyte : inRangeB (addr + BitVec.ofNat 64 off) (base, BitVec.ofNat 64 len) = false := by
      simp only [inRangeB, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_sub, hadd, hlen]
      omega
    simp only [spanOverlapsRangeAux, hbyte, Bool.false_or]
    exact ih (off + 1) (by omega)

private theorem spanOverlapsRangeB_true_first {addr base : BitVec 64} (w len : Nat)
    (hw : 0 < w)
    (ha : addr.toNat + w < 2 ^ 64) (hb : base.toNat + len < 2 ^ 64)
    (hlo : base.toNat ≤ addr.toNat) (hhi : addr.toNat < base.toNat + len) :
    spanOverlapsRangeB addr w (base, BitVec.ofNat 64 len) = true := by
  have _ := addr.isLt
  have _ := base.isLt
  cases w with
  | zero => omega
  | succ w' =>
    unfold spanOverlapsRangeB spanOverlapsRangeAux
    have hlen : (BitVec.ofNat 64 len).toNat = len := by
      simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have h0 : inRangeB (addr + BitVec.ofNat 64 0) (base, BitVec.ofNat 64 len) = true := by
      simp only [inRangeB, BitVec.add_zero, BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, hlen]
      omega
    simp only [h0, Bool.true_or]

private theorem req_span_disjoint_gpu_regions {sysPtr reqPtr : BitVec 64}
    (hd : GpuBuffersDisjoint sysPtr reqPtr) {rOff : Nat} (hr : rOff + 8 ≤ 64) :
    protectedReadEvents (gpuProtectedRegions sysPtr) (reqPtr + BitVec.ofNat 64 rOff) 8 = [] ∧
    ∀ v, protectedWriteEvents (gpuProtectedRegions sysPtr) (reqPtr + BitVec.ofNat 64 rOff) 8 v = [] := by
  rcases hd with ⟨hsys, hreq, hsep⟩
  have haddr : (reqPtr + BitVec.ofNat 64 rOff).toNat = reqPtr.toNat + rOff := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h64 : (sysPtr + 64#64).toNat = sysPtr.toNat + 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h192 : (sysPtr + 192#64).toNat = sysPtr.toNat + 192 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1 : spanOverlapsRangeB (reqPtr + BitVec.ofNat 64 rOff) 8 (sysPtr, 64#64) = false :=
    spanOverlapsRangeAux_false_of_nat 8 64 (by omega) (by omega) (by omega) 0 8 (by omega)
  have h2 : spanOverlapsRangeB (reqPtr + BitVec.ofNat 64 rOff) 8 (sysPtr + 64#64, 128#64) = false :=
    spanOverlapsRangeAux_false_of_nat 8 128 (by omega) (by omega) (by omega) 0 8 (by omega)
  have h3 : spanOverlapsRangeB (reqPtr + BitVec.ofNat 64 rOff) 8 (sysPtr + 192#64, 64#64) = false :=
    spanOverlapsRangeAux_false_of_nat 8 64 (by omega) (by omega) (by omega) 0 8 (by omega)
  refine ⟨?_, fun v => ?_⟩
  · simp [protectedReadEvents, gpuProtectedRegions, h1, h2, h3]
  · simp [protectedWriteEvents, gpuProtectedRegions, h1, h2, h3]

private theorem sys_cap_read_events {sysPtr : BitVec 64} (hsys : sysPtr.toNat + 256 < 2 ^ 64)
    {off : Nat} (hoff : off + 8 ≤ 64) :
    protectedReadEvents (gpuProtectedRegions sysPtr) (sysPtr + BitVec.ofNat 64 off) 8 =
      [.readProtected GPU_CAP_REGION_ID (sysPtr + BitVec.ofNat 64 off)] := by
  have haddr : (sysPtr + BitVec.ofNat 64 off).toNat = sysPtr.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h64 : (sysPtr + 64#64).toNat = sysPtr.toNat + 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h192 : (sysPtr + 192#64).toNat = sysPtr.toNat + 192 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1 : spanOverlapsRangeB (sysPtr + BitVec.ofNat 64 off) 8 (sysPtr, 64#64) = true :=
    spanOverlapsRangeB_true_first 8 64 (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 : spanOverlapsRangeB (sysPtr + BitVec.ofNat 64 off) 8 (sysPtr + 64#64, 128#64) = false :=
    spanOverlapsRangeAux_false_of_nat 8 128 (by omega) (by omega) (by omega) 0 8 (by omega)
  have h3 : spanOverlapsRangeB (sysPtr + BitVec.ofNat 64 off) 8 (sysPtr + 192#64, 64#64) = false :=
    spanOverlapsRangeAux_false_of_nat 8 64 (by omega) (by omega) (by omega) 0 8 (by omega)
  simp [protectedReadEvents, gpuProtectedRegions, h1, h2, h3]

private theorem sys_surf_read_events {sysPtr : BitVec 64} (hsys : sysPtr.toNat + 256 < 2 ^ 64)
    {off : Nat} (hlo : 64 ≤ off) (hhi : off + 8 ≤ 192) :
    protectedReadEvents (gpuProtectedRegions sysPtr) (sysPtr + BitVec.ofNat 64 off) 8 =
      [.readProtected GPU_SURF_REGION_ID (sysPtr + BitVec.ofNat 64 off)] := by
  have haddr : (sysPtr + BitVec.ofNat 64 off).toNat = sysPtr.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h64 : (sysPtr + 64#64).toNat = sysPtr.toNat + 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h192 : (sysPtr + 192#64).toNat = sysPtr.toNat + 192 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1 : spanOverlapsRangeB (sysPtr + BitVec.ofNat 64 off) 8 (sysPtr, 64#64) = false :=
    spanOverlapsRangeAux_false_of_nat 8 64 (by omega) (by omega) (by omega) 0 8 (by omega)
  have h2 : spanOverlapsRangeB (sysPtr + BitVec.ofNat 64 off) 8 (sysPtr + 64#64, 128#64) = true :=
    spanOverlapsRangeB_true_first 8 128 (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3 : spanOverlapsRangeB (sysPtr + BitVec.ofNat 64 off) 8 (sysPtr + 192#64, 64#64) = false :=
    spanOverlapsRangeAux_false_of_nat 8 64 (by omega) (by omega) (by omega) 0 8 (by omega)
  simp [protectedReadEvents, gpuProtectedRegions, h1, h2, h3]

private theorem sys_fb_write_events {sysPtr : BitVec 64} (hsys : sysPtr.toNat + 256 < 2 ^ 64)
    {off : Nat} (hlo : 192 ≤ off) (hhi : off + 8 ≤ 256) (v : BitVec 64) :
    protectedWriteEvents (gpuProtectedRegions sysPtr) (sysPtr + BitVec.ofNat 64 off) 8 v =
      [.writeProtected GPU_FB_REGION_ID (sysPtr + BitVec.ofNat 64 off) v] := by
  have haddr : (sysPtr + BitVec.ofNat 64 off).toNat = sysPtr.toNat + off := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h64 : (sysPtr + 64#64).toNat = sysPtr.toNat + 64 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h192 : (sysPtr + 192#64).toNat = sysPtr.toNat + 192 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h1 : spanOverlapsRangeB (sysPtr + BitVec.ofNat 64 off) 8 (sysPtr, 64#64) = false :=
    spanOverlapsRangeAux_false_of_nat 8 64 (by omega) (by omega) (by omega) 0 8 (by omega)
  have h2 : spanOverlapsRangeB (sysPtr + BitVec.ofNat 64 off) 8 (sysPtr + 64#64, 128#64) = false :=
    spanOverlapsRangeAux_false_of_nat 8 128 (by omega) (by omega) (by omega) 0 8 (by omega)
  have h3 : spanOverlapsRangeB (sysPtr + BitVec.ofNat 64 off) 8 (sysPtr + 192#64, 64#64) = true :=
    spanOverlapsRangeB_true_first 8 64 (by omega) (by omega) (by omega) (by omega) (by omega)
  simp [protectedWriteEvents, gpuProtectedRegions, h1, h2, h3]

private theorem bv_and_bool_eq1 (b1 b2 : Bool) :
    ((if b1 then 1#64 else 0#64) &&& (if b2 then 1#64 else 0#64)) =
    if b1 && b2 then 1#64 else 0#64 := by
  cases b1 <;> cases b2 <;> decide

private theorem bv_bool_bne0 (b : Bool) :
    ((if b then 1#64 else 0#64) != 0#64) = b := by
  cases b <;> decide

/-- Clean right-associated pair builder for small blocks (reduces directly under `simp` without `List.take`). -/
@[simp] def swBlock : List StoreWorldStmt → StoreWorldStmt
  | [] => .nop
  | [s] => s
  | s :: ss => .pair s (swBlock ss)

/-! ### Child 0: `@cap_authority` (`gpuCapAuthorityProg`) + `ChildInterface` via `derive_child_interface` -/

def gpuCapAuthorityHash : String := "nx_comp_gpu_cap_authority_v1"

private def gpuCapAuthWritePermitBlock : StoreWorldStmt :=
  swBlock [
    .store .ram .u64 1 7 11,
    .store .ram .u64 1 8 14,
    .store .ram .u64 1 9 15,
    .store .ram .u64 1 10 12,
    .copy 25 4
  ]

private def gpuCapAuthSurf0Block : StoreWorldStmt :=
  swBlock [
    .setConst 24 64#64, .load .ram .u64 19 0 24,
    .setConst 24 72#64, .load .ram .u64 20 0 24,
    .setConst 24 80#64, .load .ram .u64 21 0 24,
    .binOp .eq 19 19 11,
    .binOp .eq 20 20 13,
    .binOp .band 22 19 20,
    .binOp .eq 21 21 15,
    .binOp .band 22 22 21,
    .ifNz 22 gpuCapAuthWritePermitBlock .nop
  ]

private def gpuCapAuthSurf1Block : StoreWorldStmt :=
  swBlock [
    .setConst 24 128#64, .load .ram .u64 19 0 24,
    .setConst 24 136#64, .load .ram .u64 20 0 24,
    .setConst 24 144#64, .load .ram .u64 21 0 24,
    .binOp .eq 19 19 11,
    .binOp .eq 20 20 13,
    .binOp .band 22 19 20,
    .binOp .eq 21 21 15,
    .binOp .band 22 22 21,
    .ifNz 22 gpuCapAuthWritePermitBlock .nop
  ]

private def gpuCapAuthPreludeBlock : StoreWorldStmt :=
  .pair
    (swBlock [
      .setConst 4 0#64, .setConst 5 8#64, .setConst 6 16#64, .setConst 7 32#64,
      .setConst 8 40#64, .setConst 9 48#64, .setConst 10 56#64, .setConst 11 1#64,
      .setConst 12 GPU_RIGHT_DRAW, .setConst 25 GPU_ERR_CAP_DENIED
    ])
    (.pair
      (swBlock [
        .store .ram .u64 1 7 4, .store .ram .u64 1 8 4,
        .store .ram .u64 1 9 4, .store .ram .u64 1 10 4
      ])
      (swBlock [
        .load .ram .u64 13 1 4, .load .ram .u64 14 1 5, .load .ram .u64 15 1 6,
        .load .ram .u64 16 0 4, .load .ram .u64 17 0 5, .load .ram .u64 18 0 6,
        .binOp .eq 19 16 11, .binOp .eq 20 17 13, .binOp .band 22 19 20,
        .binOp .band 21 18 12, .binOp .eq 19 21 12, .binOp .band 22 22 19
      ]))

/-- Executable `StoreWorldProg` for `@cap_authority`. -/
def gpuCapAuthorityProg : StoreWorldProg where
  numSlots := 26
  frameBytes := 208
  retSlot := 25
  body :=
    .pair gpuCapAuthPreludeBlock
      (.ifNz 22
        (.pair (.binOp .eq 23 14 4)
          (.ifNz 23 gpuCapAuthSurf0Block
            (.pair (.binOp .eq 23 14 11) (.ifNz 23 gpuCapAuthSurf1Block .nop))))
        .nop)

def gpuCapAuthorityEntryPre : StoreWorldEntryPre where
  readableConst := [(0, 256)]
  writableConst := [(1, 64)]
  hasWorldToken := true

def gpuCapAuthorityChunks : List (List UInt8) :=
  emitSWProgChunks gpuCapAuthorityProg []

theorem gpuCapAuthority_arity_ok :
    swArityOkB 2 gpuCapAuthorityProg gpuCapAuthorityEntryPre = true := rfl

theorem gpuCapAuthority_validated :
    validateStoreWorldLinked gpuCapAuthorityProg [] gpuCapAuthorityChunks gpuCapAuthorityChunks = true := rfl

theorem gpuCapAuthority_safe :
    checkStoreWorldSafeWithCallees gpuCapAuthorityProg [] gpuCapAuthorityEntryPre [] = true := rfl

theorem gpuCapAuthority_nonvacuous :
    checkSWEntryPreSat gpuCapAuthorityEntryPre = true := rfl

/-- Lifted `StoreWorldCallee` for `@cap_authority`. -/
noncomputable def gpuCapAuthoritySWCallee (targetOff : Nat) : StoreWorldCallee :=
  store_world_to_callee_contract gpuCapAuthorityHash 2 targetOff
    gpuCapAuthorityProg [] gpuCapAuthorityChunks gpuCapAuthorityChunks
    gpuCapAuthorityEntryPre []
    gpuCapAuthority_arity_ok gpuCapAuthority_validated gpuCapAuthority_safe
    (SWPreMapSound.nil [])
    (fun _ h => by cases h) (fun _ h => by cases h)
    gpuCapAuthority_nonvacuous (by decide)

/-- LinkedCallee for `@cap_authority` carrying `GpuBuffersDisjoint` in its call precondition. -/
noncomputable def gpuCapAuthorityLinkedCallee (targetOff : Nat) : LinkedCallee :=
  strengthenLinkedCalleePre2 (gpuCapAuthoritySWCallee targetOff).linked (Nat.le_refl 2) GpuBuffersDisjoint

/-- Exported call-site event summary for `@cap_authority`. -/
def gpuCapAuthorityCallEvents (sysPtr reqPtr _ _ : BitVec 64) (mem : Mem) : List ProtectedEvent :=
  let req := gpuReqFromMem reqPtr mem
  if gpuAuthorityApprovesMem sysPtr mem GPU_CAP_AUTH_ID req then
    [.invokeAuthority GPU_CAP_AUTH_ID req
      (some (mkDrawPermit req.principal req.objectId req.generation req.rights))]
  else
    [.invokeAuthority GPU_CAP_AUTH_ID req none]

/-- Independent behavioral postcondition for `@cap_authority`. -/
def gpuCapAuthorityPost (sysPtr reqPtr _ _ : BitVec 64) (mem : Mem)
    (ret : BitVec 64) (mem' : Mem) : Prop :=
  let req := gpuReqFromMem reqPtr mem
  (∀ off : Nat, off + 8 ≤ 256 →
    readU64 mem' (sysPtr + BitVec.ofNat 64 off) = readU64 mem (sysPtr + BitVec.ofNat 64 off)) ∧
  gpuFramebufferUnchanged sysPtr mem mem' ∧
  readU64 mem' reqPtr = readU64 mem reqPtr ∧
  readU64 mem' (reqPtr + 8#64) = readU64 mem (reqPtr + 8#64) ∧
  readU64 mem' (reqPtr + 16#64) = readU64 mem (reqPtr + 16#64) ∧
  readU64 mem' (reqPtr + 24#64) = readU64 mem (reqPtr + 24#64) ∧
  (if gpuAuthorityApprovesMem sysPtr mem GPU_CAP_AUTH_ID req then
    ret = GPU_RC_OK ∧
    readU64 mem' (reqPtr + 32#64) = 1#64 ∧
    readU64 mem' (reqPtr + 40#64) = req.objectId ∧
    readU64 mem' (reqPtr + 48#64) = req.generation ∧
    readU64 mem' (reqPtr + 56#64) = GPU_RIGHT_DRAW
   else
    ret = GPU_ERR_CAP_DENIED ∧
    readU64 mem' (reqPtr + 32#64) = 0#64)

/-- Independent `ChildSpec` for `@cap_authority`. -/
def gpuCapAuthoritySpec : ChildSpec where
  fnHash := gpuCapAuthorityHash
  arity := 2
  precond := fun a0 a1 a2 a3 _ r w =>
    SWEntryPreSatRaw gpuCapAuthorityEntryPre a0 a1 a2 a3 r w ∧ GpuBuffersDisjoint a0 a1
  postcond := gpuCapAuthorityPost
  bodyCfg := fun sysPtr _ _ _ _ => { protectedRegions := gpuProtectedRegions sysPtr }
  bodyPolicy := fun _ _ _ _ _ => gpuCapAuthorityBodyPolicy
  callEvents := gpuCapAuthorityCallEvents
  callEventsBound := fun sysPtr reqPtr _ _ mem ret _ evs =>
    let req := gpuReqFromMem reqPtr mem
    if gpuAuthorityApprovesMem sysPtr mem GPU_CAP_AUTH_ID req then
      ret = GPU_RC_OK ∧
      evs = [.invokeAuthority GPU_CAP_AUTH_ID req
               (some (mkDrawPermit req.principal req.objectId req.generation req.rights))]
    else
      ret = GPU_ERR_CAP_DENIED ∧
      evs = [.invokeAuthority GPU_CAP_AUTH_ID req none]
  maxStackBytes := 256
  stepBound := fun a0 a1 a2 a3 mem => swInclusiveStepBoundRaw gpuCapAuthorityProg [] a0 a1 a2 a3 mem

private theorem write4_req_permit_props {sysPtr reqPtr v0 v1 v2 v3 : BitVec 64} {m : Mem}
    (hd : GpuBuffersDisjoint sysPtr reqPtr) :
    let m1 := writeU64 m (reqPtr + 32#64) v0
    let m2 := writeU64 m1 (reqPtr + 40#64) v1
    let m3 := writeU64 m2 (reqPtr + 48#64) v2
    let m4 := writeU64 m3 (reqPtr + 56#64) v3
    (∀ off : Nat, off + 8 ≤ 256 →
      readU64 m4 (sysPtr + BitVec.ofNat 64 off) = readU64 m (sysPtr + BitVec.ofNat 64 off)) ∧
    gpuFramebufferUnchanged sysPtr m m4 ∧
    readU64 m4 reqPtr = readU64 m reqPtr ∧
    readU64 m4 (reqPtr + 8#64) = readU64 m (reqPtr + 8#64) ∧
    readU64 m4 (reqPtr + 16#64) = readU64 m (reqPtr + 16#64) ∧
    readU64 m4 (reqPtr + 24#64) = readU64 m (reqPtr + 24#64) ∧
    readU64 m4 (reqPtr + 32#64) = v0 ∧
    readU64 m4 (reqPtr + 40#64) = v1 ∧
    readU64 m4 (reqPtr + 48#64) = v2 ∧
    readU64 m4 (reqPtr + 56#64) = v3 := by
  have hreq := hd.2.1
  have hr := fun (m0 : Mem) (o1 o2 : Nat) (ho1 : o1 + 8 ≤ 64) (ho2 : o2 + 8 ≤ 64)
      (hsep : o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) (v : BitVec 64) =>
    readU64_writeU64_same_buf (m := m0) (base := reqPtr) (bound := 64) hreq ho1 ho2 hsep (v := v)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off hoff
    rw [readU64_writeU64_sys_req hd hoff (rOff := 56) (by omega),
        readU64_writeU64_sys_req hd hoff (rOff := 48) (by omega),
        readU64_writeU64_sys_req hd hoff (rOff := 40) (by omega),
        readU64_writeU64_sys_req hd hoff (rOff := 32) (by omega)]
  · exact gpuFramebufferUnchanged_trans
      (gpuFramebufferUnchanged_trans
        (gpuFramebufferUnchanged_trans
          (writeU64_req_preserves_fb hd (rOff := 32) (by omega))
          (writeU64_req_preserves_fb hd (rOff := 40) (by omega)))
        (writeU64_req_preserves_fb hd (rOff := 48) (by omega)))
      (writeU64_req_preserves_fb hd (rOff := 56) (by omega))
  · have h1 := hr (writeU64 (writeU64 (writeU64 m (reqPtr + 32#64) v0) (reqPtr + 40#64) v1) (reqPtr + 48#64) v2) 56 0 (by omega) (by omega) (by omega) v3
    have h2 := hr (writeU64 (writeU64 m (reqPtr + 32#64) v0) (reqPtr + 40#64) v1) 48 0 (by omega) (by omega) (by omega) v2
    have h3 := hr (writeU64 m (reqPtr + 32#64) v0) 40 0 (by omega) (by omega) (by omega) v1
    have h4 := hr m 32 0 (by omega) (by omega) (by omega) v0
    simpa [BitVec.add_zero] using h1.trans (h2.trans (h3.trans h4))
  · exact (hr _ 56 8 (by omega) (by omega) (by omega) v3).trans
      ((hr _ 48 8 (by omega) (by omega) (by omega) v2).trans
        ((hr _ 40 8 (by omega) (by omega) (by omega) v1).trans
          (hr _ 32 8 (by omega) (by omega) (by omega) v0)))
  · exact (hr _ 56 16 (by omega) (by omega) (by omega) v3).trans
      ((hr _ 48 16 (by omega) (by omega) (by omega) v2).trans
        ((hr _ 40 16 (by omega) (by omega) (by omega) v1).trans
          (hr _ 32 16 (by omega) (by omega) (by omega) v0)))
  · exact (hr _ 56 24 (by omega) (by omega) (by omega) v3).trans
      ((hr _ 48 24 (by omega) (by omega) (by omega) v2).trans
        ((hr _ 40 24 (by omega) (by omega) (by omega) v1).trans
          (hr _ 32 24 (by omega) (by omega) (by omega) v0)))
  · rw [hr _ 56 32 (by omega) (by omega) (by omega) v3,
        hr _ 48 32 (by omega) (by omega) (by omega) v2,
        hr _ 40 32 (by omega) (by omega) (by omega) v1,
        NobleMemSem.readU64_writeU64_same]
  · rw [hr _ 56 40 (by omega) (by omega) (by omega) v3,
        hr _ 48 40 (by omega) (by omega) (by omega) v2,
        NobleMemSem.readU64_writeU64_same]
  · rw [hr _ 56 48 (by omega) (by omega) (by omega) v3,
        NobleMemSem.readU64_writeU64_same]
  · exact NobleMemSem.readU64_writeU64_same _ _ _

private theorem beq_some_some {α : Type} [BEq α] (a b : α) : (some a == some b) = (a == b) := rfl
private theorem beq_none_some {α : Type} [BEq α] (b : α) : (none == some b) = false := rfl

private theorem gpuCapAuthority_eval_spec
    (sysPtr reqPtr a2 a3 : BitVec 64) (mem : Mem)
    (hd : GpuBuffersDisjoint sysPtr reqPtr) :
    let cfg : ProtectedEventConfig := { protectedRegions := gpuProtectedRegions sysPtr }
    let r := evalWithEvents cfg gpuCapAuthorityProg [] sysPtr reqPtr a2 a3 mem
    gpuCapAuthorityPost sysPtr reqPtr a2 a3 mem r.1 r.2.1 ∧
    EventTraceAuthorized gpuCapAuthorityBodyPolicy r.2.2 := by
  have hsys := hd.1
  have hr0 := req_span_disjoint_gpu_regions hd (rOff := 0) (by omega)
  have hr8 := req_span_disjoint_gpu_regions hd (rOff := 8) (by omega)
  have hr16 := req_span_disjoint_gpu_regions hd (rOff := 16) (by omega)
  have hr32 := req_span_disjoint_gpu_regions hd (rOff := 32) (by omega)
  have hr40 := req_span_disjoint_gpu_regions hd (rOff := 40) (by omega)
  have hr48 := req_span_disjoint_gpu_regions hd (rOff := 48) (by omega)
  have hr56 := req_span_disjoint_gpu_regions hd (rOff := 56) (by omega)
  have hc0 := sys_cap_read_events hsys (off := 0) (by omega)
  have hc8 := sys_cap_read_events hsys (off := 8) (by omega)
  have hc16 := sys_cap_read_events hsys (off := 16) (by omega)
  have hs64 := sys_surf_read_events hsys (off := 64) (by omega) (by omega)
  have hs72 := sys_surf_read_events hsys (off := 72) (by omega) (by omega)
  have hs80 := sys_surf_read_events hsys (off := 80) (by omega) (by omega)
  have hs128 := sys_surf_read_events hsys (off := 128) (by omega) (by omega)
  have hs136 := sys_surf_read_events hsys (off := 136) (by omega) (by omega)
  have hs144 := sys_surf_read_events hsys (off := 144) (by omega) (by omega)
  have hclr := write4_req_permit_props (v0 := 0#64) (v1 := 0#64) (v2 := 0#64) (v3 := 0#64) (m := mem) hd
  rcases hclr with ⟨hclr_sys, hclr_fb, hclr_r0, hclr_r8, hclr_r16, hclr_r24, hclr_r32, _, _, _⟩
  have hsys0 := hclr_sys 0 (by omega); simp only [BitVec.add_zero] at hsys0
  have hsys8 := hclr_sys 8 (by omega)
  have hsys16 := hclr_sys 16 (by omega)
  have hsys64 := hclr_sys 64 (by omega)
  have hsys72 := hclr_sys 72 (by omega)
  have hsys80 := hclr_sys 80 (by omega)
  have hsys128 := hclr_sys 128 (by omega)
  have hsys136 := hclr_sys 136 (by omega)
  have hsys144 := hclr_sys 144 (by omega)
  have hr0' : protectedReadEvents (gpuProtectedRegions sysPtr) reqPtr 8 = [] := by
    simpa only [BitVec.add_zero] using hr0.1
  have hc0' : protectedReadEvents (gpuProtectedRegions sysPtr) sysPtr 8 =
      [.readProtected GPU_CAP_REGION_ID sysPtr] := by
    simpa only [BitVec.add_zero] using hc0
  simp only [evalWithEvents, gpuCapAuthorityProg, gpuCapAuthPreludeBlock,
    gpuCapAuthSurf0Block, gpuCapAuthSurf1Block, gpuCapAuthWritePermitBlock, swBlock,
    evalStoreWorldStmtWithEvents, initSlotEnv, updateSlot, evalScalarBinOp,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    readLoadWidth, writeStoreWidth, LoadWidth.byteWidth, StoreWidth.byteWidth,
    BitVec.add_zero, hr0', hr8.1, hr16.1, hr32.2, hr40.2, hr48.2, hr56.2,
    hc0', hc8, hc16, hs64, hs72, hs80, hs128, hs136, hs144,
    hclr_r0, hclr_r8, hclr_r16,
    hsys0, hsys8, hsys16, hsys64, hsys72, hsys80, hsys128, hsys136, hsys144,
    bv_and_bool_eq1, bv_bool_bne0, List.nil_append, List.append_nil, List.cons_append]
  cases hbCap :
      (((readU64 mem sysPtr == 1#64) && (readU64 mem (sysPtr + 8#64) == readU64 mem reqPtr)) &&
       ((readU64 mem (sysPtr + 16#64) &&& GPU_RIGHT_DRAW) == GPU_RIGHT_DRAW))
  · have happ_false :
        gpuAuthorityApprovesMem sysPtr mem GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) = false := by
      simp only [gpuAuthorityApprovesMem, gpuReqFromMem, beq_self_eq_true, Bool.true_and,
        hbCap, Bool.false_and]
    simp only [Bool.false_eq_true, ↓reduceIte, gpuCapAuthorityPost, happ_false,
      updateSlot, Nat.reduceBEq]
    refine ⟨⟨hclr_sys, hclr_fb, hclr_r0, hclr_r8, hclr_r16, hclr_r24, trivial, hclr_r32⟩, ?_⟩
    simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
      stepEventTraceAuth, gpuCapAuthorityBodyPolicy, GPU_CAP_REGION_ID]
  · simp only [↓reduceIte]
    cases hs0 : (readU64 mem (reqPtr + 8#64) == 0#64)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hs1 : (readU64 mem (reqPtr + 8#64) == 1#64)
      · simp only [Bool.false_eq_true, ↓reduceIte, gpuCapAuthorityPost, gpuAuthorityApprovesMem,
          gpuReqFromMem, gpuSurfOwnerOf, gpuLiveGenOf, hs0, hs1, beq_none_some,
          Bool.and_false, updateSlot, Nat.reduceBEq]
        refine ⟨⟨hclr_sys, hclr_fb, hclr_r0, hclr_r8, hclr_r16, hclr_r24, trivial, hclr_r32⟩, ?_⟩
        simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
          stepEventTraceAuth, gpuCapAuthorityBodyPolicy, GPU_CAP_REGION_ID]
      · simp only [↓reduceIte]
        have happ_eq : gpuAuthorityApprovesMem sysPtr mem GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) =
            (((readU64 mem (sysPtr + 128#64) == 1#64) &&
              (readU64 mem (sysPtr + 136#64) == readU64 mem reqPtr)) &&
             (readU64 mem (sysPtr + 144#64) == readU64 mem (reqPtr + 16#64))) := by
          simp only [gpuAuthorityApprovesMem, gpuReqFromMem, gpuSurfOwnerOf, gpuLiveGenOf,
            beq_self_eq_true, Bool.true_and, hs0, hs1, Bool.false_eq_true, ↓reduceIte]
          have hcapT := hbCap
          simp only [Bool.and_eq_true] at hcapT
          simp only [hcapT.1.1, hcapT.1.2, hcapT.2, Bool.true_and]
          cases h1 : (readU64 mem (sysPtr + 128#64) == 1#64) <;>
            cases h2 : (readU64 mem (sysPtr + 136#64) == readU64 mem reqPtr) <;>
            cases h3 : (readU64 mem (sysPtr + 144#64) == readU64 mem (reqPtr + 16#64)) <;>
            simp only [h2, h3, Bool.false_eq_true, ↓reduceIte, beq_some_some, beq_none_some,
              Bool.and_true, Bool.and_false]
        cases hbS1 : (((readU64 mem (sysPtr + 128#64) == 1#64) &&
            (readU64 mem (sysPtr + 136#64) == readU64 mem reqPtr)) &&
            (readU64 mem (sysPtr + 144#64) == readU64 mem (reqPtr + 16#64)))
        · simp only [Bool.false_eq_true, ↓reduceIte, gpuCapAuthorityPost, happ_eq, hbS1,
            updateSlot, Nat.reduceBEq]
          refine ⟨⟨hclr_sys, hclr_fb, hclr_r0, hclr_r8, hclr_r16, hclr_r24, trivial, hclr_r32⟩, ?_⟩
          simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
            stepEventTraceAuth, gpuCapAuthorityBodyPolicy, GPU_CAP_REGION_ID, GPU_SURF_REGION_ID]
        · simp only [↓reduceIte, gpuCapAuthorityPost, happ_eq, hbS1,
            updateSlot, Nat.reduceBEq]
          have hwr := write4_req_permit_props (v0 := 1#64) (v1 := readU64 mem (reqPtr + 8#64))
            (v2 := readU64 mem (reqPtr + 16#64)) (v3 := GPU_RIGHT_DRAW)
            (m := writeU64 (writeU64 (writeU64 (writeU64 mem (reqPtr + 32#64) 0#64)
                    (reqPtr + 40#64) 0#64) (reqPtr + 48#64) 0#64) (reqPtr + 56#64) 0#64) hd
          rcases hwr with ⟨hw_sys, hw_fb, hw_r0, hw_r8, hw_r16, hw_r24, hw_r32, hw_r40, hw_r48, hw_r56⟩
          refine ⟨⟨fun off hoff => (hw_sys off hoff).trans (hclr_sys off hoff),
                   gpuFramebufferUnchanged_trans hclr_fb hw_fb,
                   hw_r0.trans hclr_r0, hw_r8.trans hclr_r8, hw_r16.trans hclr_r16, hw_r24.trans hclr_r24,
                   rfl, hw_r32, hw_r40, hw_r48, hw_r56⟩, ?_⟩
          simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
            stepEventTraceAuth, gpuCapAuthorityBodyPolicy, GPU_CAP_REGION_ID, GPU_SURF_REGION_ID]
    · simp only [↓reduceIte]
      have happ_eq : gpuAuthorityApprovesMem sysPtr mem GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) =
          (((readU64 mem (sysPtr + 64#64) == 1#64) &&
            (readU64 mem (sysPtr + 72#64) == readU64 mem reqPtr)) &&
           (readU64 mem (sysPtr + 80#64) == readU64 mem (reqPtr + 16#64))) := by
        simp only [gpuAuthorityApprovesMem, gpuReqFromMem, gpuSurfOwnerOf, gpuLiveGenOf,
          beq_self_eq_true, Bool.true_and, hs0, ↓reduceIte]
        have hcapT := hbCap
        simp only [Bool.and_eq_true] at hcapT
        simp only [hcapT.1.1, hcapT.1.2, hcapT.2, Bool.true_and]
        cases h1 : (readU64 mem (sysPtr + 64#64) == 1#64) <;>
          cases h2 : (readU64 mem (sysPtr + 72#64) == readU64 mem reqPtr) <;>
          cases h3 : (readU64 mem (sysPtr + 80#64) == readU64 mem (reqPtr + 16#64)) <;>
          simp only [h2, h3, Bool.false_eq_true, ↓reduceIte, beq_some_some, beq_none_some,
            Bool.and_true, Bool.and_false]
      cases hbS0 : (((readU64 mem (sysPtr + 64#64) == 1#64) &&
          (readU64 mem (sysPtr + 72#64) == readU64 mem reqPtr)) &&
          (readU64 mem (sysPtr + 80#64) == readU64 mem (reqPtr + 16#64)))
      · simp only [Bool.false_eq_true, ↓reduceIte, gpuCapAuthorityPost, happ_eq, hbS0,
          updateSlot, Nat.reduceBEq]
        refine ⟨⟨hclr_sys, hclr_fb, hclr_r0, hclr_r8, hclr_r16, hclr_r24, trivial, hclr_r32⟩, ?_⟩
        simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
          stepEventTraceAuth, gpuCapAuthorityBodyPolicy, GPU_CAP_REGION_ID, GPU_SURF_REGION_ID]
      · simp only [↓reduceIte, gpuCapAuthorityPost, happ_eq, hbS0,
          updateSlot, Nat.reduceBEq]
        have hwr := write4_req_permit_props (v0 := 1#64) (v1 := readU64 mem (reqPtr + 8#64))
          (v2 := readU64 mem (reqPtr + 16#64)) (v3 := GPU_RIGHT_DRAW)
          (m := writeU64 (writeU64 (writeU64 (writeU64 mem (reqPtr + 32#64) 0#64)
                  (reqPtr + 40#64) 0#64) (reqPtr + 48#64) 0#64) (reqPtr + 56#64) 0#64) hd
        rcases hwr with ⟨hw_sys, hw_fb, hw_r0, hw_r8, hw_r16, hw_r24, hw_r32, hw_r40, hw_r48, hw_r56⟩
        refine ⟨⟨fun off hoff => (hw_sys off hoff).trans (hclr_sys off hoff),
                 gpuFramebufferUnchanged_trans hclr_fb hw_fb,
                 hw_r0.trans hclr_r0, hw_r8.trans hclr_r8, hw_r16.trans hclr_r16, hw_r24.trans hclr_r24,
                 rfl, hw_r32, hw_r40, hw_r48, hw_r56⟩, ?_⟩
        simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
          stepEventTraceAuth, gpuCapAuthorityBodyPolicy, GPU_CAP_REGION_ID, GPU_SURF_REGION_ID]

/-- Fact 1 (`ChildSourceFact`) for `@cap_authority`. -/
theorem gpuCapAuthority_source_fact :
    ChildSourceFact gpuCapAuthorityProg [] gpuCapAuthoritySpec where
  safe := by
    intro a0 a1 a2 a3 mem r w ⟨hpre, _⟩
    exact checkStoreWorldSafeWithCallees_sound_raw gpuCapAuthorityProg [] gpuCapAuthorityEntryPre []
      gpuCapAuthority_safe (SWPreMapSound.nil []) a0 a1 a2 a3 mem r w hpre
  post_ok := by
    intro a0 a1 a2 a3 mem r w ⟨_, hd⟩
    exact (gpuCapAuthority_eval_spec a0 a1 a2 a3 mem hd).1
  frame_ok := by
    intro a0 a1 a2 a3 mem r w ⟨hpre, _⟩
    dsimp only
    have hsafe := checkStoreWorldSafeWithCallees_sound_raw gpuCapAuthorityProg [] gpuCapAuthorityEntryPre []
      gpuCapAuthority_safe (SWPreMapSound.nil []) a0 a1 a2 a3 mem r w hpre
    have herase := evalWithEvents_erases_to_evalStoreWorldProg
      (gpuCapAuthoritySpec.bodyCfg a0 a1 a2 a3 mem) gpuCapAuthorityProg [] a0 a1 a2 a3 mem
    have h2 : (evalWithEvents (gpuCapAuthoritySpec.bodyCfg a0 a1 a2 a3 mem)
        gpuCapAuthorityProg [] a0 a1 a2 a3 mem).2.1 =
        (evalStoreWorldProg gpuCapAuthorityProg [] a0 a1 a2 a3 mem).2 :=
      congrArg Prod.snd herase
    simp only [List.map_nil]
    rw [h2]
    exact evalStoreWorldStmt_frame_preserved [] (fun _ h => by cases h)
      gpuCapAuthorityProg.body r w (initSlotEnv a0 a1 a2 a3) { mem := mem } hsafe.2
  body_events_authorized := by
    intro a0 a1 a2 a3 mem r w ⟨_, hd⟩
    exact (gpuCapAuthority_eval_spec a0 a1 a2 a3 mem hd).2
  call_events_bound := by
    intro a0 a1 a2 a3 mem r w ⟨_, hd⟩
    have hp := (gpuCapAuthority_eval_spec a0 a1 a2 a3 mem hd).1
    rcases hp with ⟨_, _, _, _, _, _, hret⟩
    simp only [gpuCapAuthoritySpec, gpuCapAuthorityCallEvents] at hret ⊢
    cases h : gpuAuthorityApprovesMem a0 mem GPU_CAP_AUTH_ID (gpuReqFromMem a1 mem) <;>
      simp [h] at hret ⊢
    · exact hret.1
    · exact hret.1
  stack_bound_ok := by decide
  step_bound_ok := fun _ _ _ _ _ _ _ _ => Nat.le_refl _

/-- Fact 2 (`ChildByteFact`) for `@cap_authority` via `childByteFact_of_validateStoreWorldLinked`. -/
theorem gpuCapAuthority_byte_fact (targetOff : Nat) :
    ChildByteFact gpuCapAuthorityProg [] gpuCapAuthorityChunks.flatten
      (gpuCapAuthorityLinkedCallee targetOff).execFn
      (gpuCapAuthorityLinkedCallee targetOff).peakStackFn
      gpuCapAuthoritySpec.precond :=
  childByteFact_of_validateStoreWorldLinked gpuCapAuthorityHash 2
    gpuCapAuthorityProg [] gpuCapAuthorityChunks gpuCapAuthorityChunks
    gpuCapAuthorityEntryPre [] gpuCapAuthoritySpec.precond
    gpuCapAuthority_arity_ok gpuCapAuthority_validated gpuCapAuthority_safe
    (SWPreMapSound.nil [])
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ _ _ _ h => h.1)

/-- Fact 3 (`ChildInterface`) for `@cap_authority`, constructively derived via `derive_child_interface`
(ZERO axioms!). -/
noncomputable def gpuCapAuthorityInterface (targetOff : Nat) :
    ChildInterface gpuCapAuthorityProg gpuCapAuthorityChunks.flatten gpuCapAuthoritySpec :=
  derive_child_interface gpuCapAuthority_source_fact (gpuCapAuthority_byte_fact targetOff)
    { hash_eq := rfl
      arity_eq := rfl
      bytes_eq := rfl
      execFn_eq := rfl
      peakStackFn_eq := rfl
      precond_iff := fun _ _ _ _ _ _ _ => Iff.rfl
      specRet_eq := fun _ _ _ _ _ => rfl
      specMem_eq := fun _ _ _ _ _ => rfl
      stack_le := Nat.le_refl _
      stack_bound := show swStaticStackBound gpuCapAuthorityProg [] ≤ 256 by decide
      step_le := fun _ _ _ _ _ => Nat.le_refl _
      step_bound := fun _ _ _ _ _ _ _ _ => Nat.le_refl _ }

/-! ### Child 1: `@gpu_fb_commit` (`gpuFbCommitProg`) + `ChildInterface` via `derive_child_interface` -/

def gpuFbCommitHash : String := "nx_comp_gpu_fb_commit_v1"

private def gpuFbCommitPreludeBlock : StoreWorldStmt :=
  .pair
    (swBlock [
      .setConst 4 0#64, .setConst 5 8#64, .setConst 6 24#64, .setConst 7 32#64,
      .setConst 8 40#64, .setConst 9 48#64, .setConst 10 56#64, .setConst 11 1#64,
      .setConst 12 GPU_RIGHT_DRAW, .setConst 23 GPU_ERR_CAP_DENIED
    ])
    (swBlock [
      .load .ram .u64 13 1 5,   -- req_surface
      .load .ram .u64 14 1 6,   -- req_rgba
      .load .ram .u64 15 1 7,   -- permit_valid
      .load .ram .u64 16 1 8,   -- permit_surface
      .load .ram .u64 17 1 9,   -- permit_gen
      .load .ram .u64 18 1 10,  -- permit_rights
      -- Consume affine permit immediately so it cannot be replayed
      .store .ram .u64 1 7 4,
      -- Check permit_valid == 1 & (permit_rights & 4) == 4
      .binOp .eq 19 15 11,
      .binOp .band 20 18 12,
      .binOp .eq 21 20 12,
      .binOp .band 19 19 21
    ])

private def gpuFbCommitSurf0Block : StoreWorldStmt :=
  swBlock [
    .setConst 22 64#64, .load .ram .u64 19 0 22,
    .setConst 22 80#64, .load .ram .u64 20 0 22,
    .binOp .eq 19 19 11,
    .binOp .eq 20 20 17,
    .binOp .band 19 19 20,
    .ifNz 19
      (swBlock [.setConst 22 192#64, .store .ram .u64 0 22 14, .copy 23 4])
      (.setConst 23 GPU_ERR_STALE_GEN)
  ]

private def gpuFbCommitSurf1Block : StoreWorldStmt :=
  swBlock [
    .setConst 22 128#64, .load .ram .u64 19 0 22,
    .setConst 22 144#64, .load .ram .u64 20 0 22,
    .binOp .eq 19 19 11,
    .binOp .eq 20 20 17,
    .binOp .band 19 19 20,
    .ifNz 19
      (swBlock [.setConst 22 200#64, .store .ram .u64 0 22 14, .copy 23 4])
      (.setConst 23 GPU_ERR_STALE_GEN)
  ]

/-- Executable `StoreWorldProg` for `@gpu_fb_commit` (protected framebuffer sink).
NEVER reads Region 1 (capability table); ONLY writes Region 3 (framebuffer) upon verifying
a present, matching-surface, live-generation, `GPU_RIGHT_DRAW` permit! -/
def gpuFbCommitProg : StoreWorldProg where
  numSlots := 24
  frameBytes := 192
  retSlot := 23
  body :=
    .pair gpuFbCommitPreludeBlock
      (.ifNz 19
        (.pair (.binOp .eq 20 16 13)
          (.ifNz 20
            (.pair (.binOp .eq 21 13 4)
              (.ifNz 21 gpuFbCommitSurf0Block
                (.pair (.binOp .eq 21 13 11) (.ifNz 21 gpuFbCommitSurf1Block .nop))))
            (.setConst 23 GPU_ERR_WRONG_SURFACE)))
        .nop)

def gpuFbCommitEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 256), (1, 64)]
  hasWorldToken := true

def gpuFbCommitChunks : List (List UInt8) :=
  emitSWProgChunks gpuFbCommitProg []

theorem gpuFbCommit_arity_ok :
    swArityOkB 2 gpuFbCommitProg gpuFbCommitEntryPre = true := rfl

theorem gpuFbCommit_validated :
    validateStoreWorldLinked gpuFbCommitProg [] gpuFbCommitChunks gpuFbCommitChunks = true := rfl

theorem gpuFbCommit_safe :
    checkStoreWorldSafeWithCallees gpuFbCommitProg [] gpuFbCommitEntryPre [] = true := rfl

theorem gpuFbCommit_nonvacuous :
    checkSWEntryPreSat gpuFbCommitEntryPre = true := rfl

/-- Lifted `StoreWorldCallee` for `@gpu_fb_commit`. -/
noncomputable def gpuFbCommitSWCallee (targetOff : Nat) : StoreWorldCallee :=
  store_world_to_callee_contract gpuFbCommitHash 2 targetOff
    gpuFbCommitProg [] gpuFbCommitChunks gpuFbCommitChunks
    gpuFbCommitEntryPre []
    gpuFbCommit_arity_ok gpuFbCommit_validated gpuFbCommit_safe
    (SWPreMapSound.nil [])
    (fun _ h => by cases h) (fun _ h => by cases h)
    gpuFbCommit_nonvacuous (by decide)

/-- LinkedCallee for `@gpu_fb_commit` carrying `GpuBuffersDisjoint` in its call precondition. -/
noncomputable def gpuFbCommitLinkedCallee (targetOff : Nat) : LinkedCallee :=
  strengthenLinkedCalleePre2 (gpuFbCommitSWCallee targetOff).linked (Nat.le_refl 2) GpuBuffersDisjoint

/-- Ground-truth permit-acceptance check performed by `@gpu_fb_commit`. -/
def gpuCommitPermitValid (sysPtr reqPtr : BitVec 64) (mem : Mem) : Bool :=
  let sId := readU64 mem (reqPtr + 8#64)
  let pVal := readU64 mem (reqPtr + 32#64)
  let pSurf := readU64 mem (reqPtr + 40#64)
  let pGen := readU64 mem (reqPtr + 48#64)
  let pRts := readU64 mem (reqPtr + 56#64)
  (pVal == 1#64) &&
  ((pRts &&& GPU_RIGHT_DRAW) == GPU_RIGHT_DRAW) &&
  (pSurf == sId) &&
  (gpuLiveGenOf sysPtr mem sId == some pGen)

/-- Exported call-site event summary for `@gpu_fb_commit`:
emits `[commitProtectedSink GPU_FB_SINK_ID reqSurface (some permit)]` iff commit succeeds,
else `[]` (fail-closed rejection, zero framebuffer mutation). -/
def gpuFbCommitCallEvents (sysPtr reqPtr _ _ : BitVec 64) (mem : Mem) : List ProtectedEvent :=
  if gpuCommitPermitValid sysPtr reqPtr mem then
    [.commitProtectedSink GPU_FB_SINK_ID (readU64 mem (reqPtr + 8#64)) (gpuPresentedPermitFromMem reqPtr mem)]
  else []

/-- Independent behavioral postcondition for `@gpu_fb_commit`. -/
def gpuFbCommitPost (sysPtr reqPtr _ _ : BitVec 64) (mem : Mem)
    (ret : BitVec 64) (mem' : Mem) : Prop :=
  let sId := readU64 mem (reqPtr + 8#64)
  let rgba := readU64 mem (reqPtr + 24#64)
  let pVal := readU64 mem (reqPtr + 32#64)
  let pSurf := readU64 mem (reqPtr + 40#64)
  let pGen := readU64 mem (reqPtr + 48#64)
  let pRts := readU64 mem (reqPtr + 56#64)
  -- Permit is always consumed
  readU64 mem' (reqPtr + 32#64) = 0#64 ∧
  if (pVal == 1#64) && ((pRts &&& GPU_RIGHT_DRAW) == GPU_RIGHT_DRAW) then
    if pSurf == sId then
      if gpuLiveGenOf sysPtr mem sId == some pGen then
        ret = GPU_RC_OK ∧
        readU64 mem' (gpuFbSlotAddr sysPtr sId) = rgba
      else
        (if sId == 0#64 || sId == 1#64 then ret = GPU_ERR_STALE_GEN else ret = GPU_ERR_CAP_DENIED) ∧
        gpuFramebufferUnchanged sysPtr mem mem'
    else
      ret = GPU_ERR_WRONG_SURFACE ∧
      gpuFramebufferUnchanged sysPtr mem mem'
  else
    ret = GPU_ERR_CAP_DENIED ∧
    gpuFramebufferUnchanged sysPtr mem mem'

/-- Independent `ChildSpec` for `@gpu_fb_commit`. -/
def gpuFbCommitSpec : ChildSpec where
  fnHash := gpuFbCommitHash
  arity := 2
  precond := fun a0 a1 a2 a3 _ r w =>
    SWEntryPreSatRaw gpuFbCommitEntryPre a0 a1 a2 a3 r w ∧ GpuBuffersDisjoint a0 a1
  postcond := gpuFbCommitPost
  bodyCfg := fun sysPtr _ _ _ _ => { protectedRegions := gpuProtectedRegions sysPtr }
  bodyPolicy := fun _ _ _ _ _ => gpuFbCommitBodyPolicy
  callEvents := gpuFbCommitCallEvents
  callEventsBound := fun sysPtr reqPtr _ _ mem ret mem' evs =>
    if gpuCommitPermitValid sysPtr reqPtr mem then
      ret = GPU_RC_OK ∧
      evs = [.commitProtectedSink GPU_FB_SINK_ID (readU64 mem (reqPtr + 8#64))
               (gpuPresentedPermitFromMem reqPtr mem)]
    else
      ret ≠ GPU_RC_OK ∧
      gpuFramebufferUnchanged sysPtr mem mem' ∧
      evs = []
  maxStackBytes := 256
  stepBound := fun a0 a1 a2 a3 mem => swInclusiveStepBoundRaw gpuFbCommitProg [] a0 a1 a2 a3 mem

private theorem gpuFbCommit_eval_spec
    (sysPtr reqPtr a2 a3 : BitVec 64) (mem : Mem)
    (hd : GpuBuffersDisjoint sysPtr reqPtr) :
    let cfg : ProtectedEventConfig := { protectedRegions := gpuProtectedRegions sysPtr }
    let r := evalWithEvents cfg gpuFbCommitProg [] sysPtr reqPtr a2 a3 mem
    gpuFbCommitPost sysPtr reqPtr a2 a3 mem r.1 r.2.1 ∧
    EventTraceAuthorized gpuFbCommitBodyPolicy r.2.2 := by
  have hsys := hd.1
  have hr8 := req_span_disjoint_gpu_regions hd (rOff := 8) (by omega)
  have hr24 := req_span_disjoint_gpu_regions hd (rOff := 24) (by omega)
  have hr32 := req_span_disjoint_gpu_regions hd (rOff := 32) (by omega)
  have hr40 := req_span_disjoint_gpu_regions hd (rOff := 40) (by omega)
  have hr48 := req_span_disjoint_gpu_regions hd (rOff := 48) (by omega)
  have hr56 := req_span_disjoint_gpu_regions hd (rOff := 56) (by omega)
  have hs64 := sys_surf_read_events hsys (off := 64) (by omega) (by omega)
  have hs80 := sys_surf_read_events hsys (off := 80) (by omega) (by omega)
  have hs128 := sys_surf_read_events hsys (off := 128) (by omega) (by omega)
  have hs144 := sys_surf_read_events hsys (off := 144) (by omega) (by omega)
  have hfb192 := sys_fb_write_events hsys (off := 192) (by omega) (by omega)
  have hfb200 := sys_fb_write_events hsys (off := 200) (by omega) (by omega)
  have hc_sys64 := readU64_writeU64_sys_req (m := mem) (v := 0#64) hd (sOff := 64) (rOff := 32) (by omega) (by omega)
  have hc_sys80 := readU64_writeU64_sys_req (m := mem) (v := 0#64) hd (sOff := 80) (rOff := 32) (by omega) (by omega)
  have hc_sys128 := readU64_writeU64_sys_req (m := mem) (v := 0#64) hd (sOff := 128) (rOff := 32) (by omega) (by omega)
  have hc_sys144 := readU64_writeU64_sys_req (m := mem) (v := 0#64) hd (sOff := 144) (rOff := 32) (by omega) (by omega)
  have hc_fb := writeU64_req_preserves_fb (m := mem) (v := 0#64) hd (rOff := 32) (by omega)
  have hc_r32 : readU64 (writeU64 mem (reqPtr + 32#64) 0#64) (reqPtr + 32#64) = 0#64 :=
    NobleMemSem.readU64_writeU64_same _ _ _
  have hfb_pres_r32 : ∀ off : Nat, off + 8 ≤ 256 → ∀ v,
      readU64 (writeU64 (writeU64 mem (reqPtr + 32#64) 0#64) (sysPtr + BitVec.ofNat 64 off) v)
        (reqPtr + 32#64) = 0#64 := by
    intro off hoff v
    rcases hd with ⟨hsys', hreq', hsep⟩
    have hp_nat : (sysPtr + BitVec.ofNat 64 off).toNat = sysPtr.toNat + off := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hq_nat : (reqPtr + 32#64).toNat = reqPtr.toNat + 32 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [readU64_writeU64_disjoint_of_nat (by omega) (by omega) (by omega), hc_r32]
  simp only [evalWithEvents, gpuFbCommitProg, gpuFbCommitPreludeBlock,
    gpuFbCommitSurf0Block, gpuFbCommitSurf1Block, swBlock,
    evalStoreWorldStmtWithEvents, initSlotEnv, updateSlot, evalScalarBinOp,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    readLoadWidth, writeStoreWidth, LoadWidth.byteWidth, StoreWidth.byteWidth,
    hr8.1, hr24.1, hr32.1, hr32.2, hr40.1, hr48.1, hr56.1,
    hs64, hs80, hs128, hs144, hfb192, hfb200,
    hc_sys64, hc_sys80, hc_sys128, hc_sys144,
    bv_and_bool_eq1, bv_bool_bne0, List.nil_append, List.append_nil, List.cons_append]
  cases hbP : ((readU64 mem (reqPtr + 32#64) == 1#64) &&
      ((readU64 mem (reqPtr + 56#64) &&& GPU_RIGHT_DRAW) == GPU_RIGHT_DRAW))
  · simp only [Bool.false_eq_true, ↓reduceIte, gpuFbCommitPost, hbP, updateSlot, Nat.reduceBEq]
    exact ⟨⟨hc_r32, trivial, hc_fb⟩, by rfl⟩
  · simp only [↓reduceIte]
    cases hbSurf : (readU64 mem (reqPtr + 40#64) == readU64 mem (reqPtr + 8#64))
    · simp only [Bool.false_eq_true, ↓reduceIte, gpuFbCommitPost, hbP, hbSurf, updateSlot, Nat.reduceBEq]
      exact ⟨⟨hc_r32, trivial, hc_fb⟩, by rfl⟩
    · simp only [↓reduceIte]
      cases hs0 : (readU64 mem (reqPtr + 8#64) == 0#64)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hs1 : (readU64 mem (reqPtr + 8#64) == 1#64)
        · simp only [Bool.false_eq_true, ↓reduceIte, gpuFbCommitPost, hbP, hbSurf,
            gpuLiveGenOf, hs0, hs1, beq_none_some, Bool.false_or, updateSlot, Nat.reduceBEq]
          exact ⟨⟨hc_r32, trivial, hc_fb⟩, by rfl⟩
        · simp only [↓reduceIte]
          have hlg : (gpuLiveGenOf sysPtr mem (readU64 mem (reqPtr + 8#64)) == some (readU64 mem (reqPtr + 48#64))) =
              ((readU64 mem (sysPtr + 128#64) == 1#64) &&
               (readU64 mem (sysPtr + 144#64) == readU64 mem (reqPtr + 48#64))) := by
            simp only [gpuLiveGenOf, hs0, hs1, Bool.false_eq_true, ↓reduceIte]
            cases h1 : (readU64 mem (sysPtr + 128#64) == 1#64) <;>
              cases h2 : (readU64 mem (sysPtr + 144#64) == readU64 mem (reqPtr + 48#64)) <;>
              simp only [h2, Bool.false_eq_true, ↓reduceIte, beq_some_some, beq_none_some,
                Bool.true_and, Bool.false_and]
          cases hbG1 : ((readU64 mem (sysPtr + 128#64) == 1#64) &&
              (readU64 mem (sysPtr + 144#64) == readU64 mem (reqPtr + 48#64)))
          · simp only [Bool.false_eq_true, ↓reduceIte, gpuFbCommitPost, hbP, hbSurf, hlg, hbG1,
              hs0, hs1, Bool.false_or, updateSlot, Nat.reduceBEq]
            refine ⟨⟨hc_r32, trivial, hc_fb⟩, ?_⟩
            simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
              stepEventTraceAuth, gpuFbCommitBodyPolicy, GPU_SURF_REGION_ID]
          · simp only [↓reduceIte, gpuFbCommitPost, hbP, hbSurf, hlg, hbG1, gpuFbSlotAddr, hs0,
              Bool.false_eq_true, updateSlot, Nat.reduceBEq]
            refine ⟨⟨hfb_pres_r32 200 (by omega) (readU64 mem (reqPtr + 24#64)), rfl,
                     NobleMemSem.readU64_writeU64_same _ _ _⟩, ?_⟩
            simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
              stepEventTraceAuth, gpuFbCommitBodyPolicy, GPU_SURF_REGION_ID, GPU_FB_REGION_ID]
      · simp only [↓reduceIte]
        have hlg : (gpuLiveGenOf sysPtr mem (readU64 mem (reqPtr + 8#64)) == some (readU64 mem (reqPtr + 48#64))) =
            ((readU64 mem (sysPtr + 64#64) == 1#64) &&
             (readU64 mem (sysPtr + 80#64) == readU64 mem (reqPtr + 48#64))) := by
          simp only [gpuLiveGenOf, hs0, ↓reduceIte]
          cases h1 : (readU64 mem (sysPtr + 64#64) == 1#64) <;>
            cases h2 : (readU64 mem (sysPtr + 80#64) == readU64 mem (reqPtr + 48#64)) <;>
            simp only [h2, Bool.false_eq_true, ↓reduceIte, beq_some_some, beq_none_some,
              Bool.true_and, Bool.false_and]
        cases hbG0 : ((readU64 mem (sysPtr + 64#64) == 1#64) &&
            (readU64 mem (sysPtr + 80#64) == readU64 mem (reqPtr + 48#64)))
        · simp only [Bool.false_eq_true, ↓reduceIte, gpuFbCommitPost, hbP, hbSurf, hlg, hbG0,
            hs0, Bool.true_or, updateSlot, Nat.reduceBEq]
          refine ⟨⟨hc_r32, trivial, hc_fb⟩, ?_⟩
          simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
            stepEventTraceAuth, gpuFbCommitBodyPolicy, GPU_SURF_REGION_ID]
        · simp only [↓reduceIte, gpuFbCommitPost, hbP, hbSurf, hlg, hbG0, gpuFbSlotAddr, hs0,
            updateSlot, Nat.reduceBEq]
          refine ⟨⟨hfb_pres_r32 192 (by omega) (readU64 mem (reqPtr + 24#64)), rfl,
                   NobleMemSem.readU64_writeU64_same _ _ _⟩, ?_⟩
          simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
            stepEventTraceAuth, gpuFbCommitBodyPolicy, GPU_SURF_REGION_ID, GPU_FB_REGION_ID]

private theorem gpuFbCommitPost_implies_callEventsBound
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) (ret : BitVec 64) (mem' : Mem)
    (hp : gpuFbCommitPost a0 a1 a2 a3 mem ret mem') :
    gpuFbCommitSpec.callEventsBound a0 a1 a2 a3 mem ret mem'
      (gpuFbCommitSpec.callEvents a0 a1 a2 a3 mem) := by
  rcases hp with ⟨_, hpost⟩
  simp only [gpuFbCommitSpec, gpuFbCommitCallEvents, gpuCommitPermitValid] at hpost ⊢
  rcases Bool.eq_false_or_eq_true ((readU64 mem (a1 + 32#64) == 1#64) &&
      ((readU64 mem (a1 + 56#64) &&& GPU_RIGHT_DRAW) == GPU_RIGHT_DRAW)) with h1 | h1
  · rcases Bool.eq_false_or_eq_true (readU64 mem (a1 + 40#64) == readU64 mem (a1 + 8#64)) with h2 | h2
    · rcases Bool.eq_false_or_eq_true
          (gpuLiveGenOf a0 mem (readU64 mem (a1 + 8#64)) == some (readU64 mem (a1 + 48#64))) with h3 | h3
      · simp only [h1, h2, h3, Bool.true_and, ↓reduceIte] at hpost ⊢
        exact ⟨hpost.1, trivial⟩
      · simp only [h1, h2, h3, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hpost ⊢
        rcases hpost with ⟨hret, hfb⟩
        refine ⟨?_, hfb, trivial⟩
        rcases Bool.eq_false_or_eq_true (readU64 mem (a1 + 8#64) == 0#64 || readU64 mem (a1 + 8#64) == 1#64) with hs | hs
        · simp only [hs, ↓reduceIte] at hret; rw [hret]; decide
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hret; rw [hret]; decide
    · simp only [h1, h2, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpost ⊢
      exact ⟨by rw [hpost.1]; decide, hpost.2, trivial⟩
  · simp only [h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpost ⊢
    exact ⟨by rw [hpost.1]; decide, hpost.2, trivial⟩

/-- Fact 1 (`ChildSourceFact`) for `@gpu_fb_commit`. -/
theorem gpuFbCommit_source_fact :
    ChildSourceFact gpuFbCommitProg [] gpuFbCommitSpec where
  safe := by
    intro a0 a1 a2 a3 mem r w ⟨hpre, _⟩
    exact checkStoreWorldSafeWithCallees_sound_raw gpuFbCommitProg [] gpuFbCommitEntryPre []
      gpuFbCommit_safe (SWPreMapSound.nil []) a0 a1 a2 a3 mem r w hpre
  post_ok := by
    intro a0 a1 a2 a3 mem r w ⟨_, hd⟩
    exact (gpuFbCommit_eval_spec a0 a1 a2 a3 mem hd).1
  frame_ok := by
    intro a0 a1 a2 a3 mem r w ⟨hpre, _⟩
    dsimp only
    have hsafe := checkStoreWorldSafeWithCallees_sound_raw gpuFbCommitProg [] gpuFbCommitEntryPre []
      gpuFbCommit_safe (SWPreMapSound.nil []) a0 a1 a2 a3 mem r w hpre
    have herase := evalWithEvents_erases_to_evalStoreWorldProg
      (gpuFbCommitSpec.bodyCfg a0 a1 a2 a3 mem) gpuFbCommitProg [] a0 a1 a2 a3 mem
    have h2 : (evalWithEvents (gpuFbCommitSpec.bodyCfg a0 a1 a2 a3 mem)
        gpuFbCommitProg [] a0 a1 a2 a3 mem).2.1 =
        (evalStoreWorldProg gpuFbCommitProg [] a0 a1 a2 a3 mem).2 :=
      congrArg Prod.snd herase
    simp only [List.map_nil]
    rw [h2]
    exact evalStoreWorldStmt_frame_preserved [] (fun _ h => by cases h)
      gpuFbCommitProg.body r w (initSlotEnv a0 a1 a2 a3) { mem := mem } hsafe.2
  body_events_authorized := by
    intro a0 a1 a2 a3 mem r w ⟨_, hd⟩
    exact (gpuFbCommit_eval_spec a0 a1 a2 a3 mem hd).2
  call_events_bound := by
    intro a0 a1 a2 a3 mem r w ⟨_, hd⟩
    exact gpuFbCommitPost_implies_callEventsBound a0 a1 a2 a3 mem _ _
      (gpuFbCommit_eval_spec a0 a1 a2 a3 mem hd).1
  stack_bound_ok := by decide
  step_bound_ok := fun _ _ _ _ _ _ _ _ => Nat.le_refl _

/-- Fact 2 (`ChildByteFact`) for `@gpu_fb_commit` via `childByteFact_of_validateStoreWorldLinked`. -/
theorem gpuFbCommit_byte_fact (targetOff : Nat) :
    ChildByteFact gpuFbCommitProg [] gpuFbCommitChunks.flatten
      (gpuFbCommitLinkedCallee targetOff).execFn
      (gpuFbCommitLinkedCallee targetOff).peakStackFn
      gpuFbCommitSpec.precond :=
  childByteFact_of_validateStoreWorldLinked gpuFbCommitHash 2
    gpuFbCommitProg [] gpuFbCommitChunks gpuFbCommitChunks
    gpuFbCommitEntryPre [] gpuFbCommitSpec.precond
    gpuFbCommit_arity_ok gpuFbCommit_validated gpuFbCommit_safe
    (SWPreMapSound.nil [])
    (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ _ _ _ _ _ _ h => h.1)

/-- Fact 3 (`ChildInterface`) for `@gpu_fb_commit`, constructively derived via `derive_child_interface`
(ZERO axioms!). -/
noncomputable def gpuFbCommitInterface (targetOff : Nat) :
    ChildInterface gpuFbCommitProg gpuFbCommitChunks.flatten gpuFbCommitSpec :=
  derive_child_interface gpuFbCommit_source_fact (gpuFbCommit_byte_fact targetOff)
    { hash_eq := rfl
      arity_eq := rfl
      bytes_eq := rfl
      execFn_eq := rfl
      peakStackFn_eq := rfl
      precond_iff := fun _ _ _ _ _ _ _ => Iff.rfl
      specRet_eq := fun _ _ _ _ _ => rfl
      specMem_eq := fun _ _ _ _ _ => rfl
      stack_le := Nat.le_refl _
      stack_bound := show swStaticStackBound gpuFbCommitProg [] ≤ 256 by decide
      step_le := fun _ _ _ _ _ => Nat.le_refl _
      step_bound := fun _ _ _ _ _ _ _ _ => Nat.le_refl _ }

/-! ### Root Caller (`os_step`): Parametric Proof & Compositional Machine Certification -/

/-- Root `os_step` StoreWorld program for protected GPU draw dispatch:
1. Calls `@cap_authority` (callee 0) to request an unforgeable `DrawPermit`.
2. Checks `authRc == 0` (fail-closed!).
3. ONLY if approved, invokes protected sink `@gpu_fb_commit` (callee 1) to consume `DrawPermit`
   and update the framebuffer; otherwise returns `authRc` with zero framebuffer commit!
Notice: ZERO direct `.load` or `.store` instructions anywhere in `osStepGpuDrawProg`! -/
def osStepGpuDrawProg : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 7
  body :=
    .pair (.callSW 4 0 gpuCapAuthorityHash [0, 1])
      (.pair (.pair (.setConst 6 0#64) (.binOp .eq 5 4 6))
        (.ifNz 5 (.callSW 7 1 gpuFbCommitHash [0, 1]) (.copy 7 4)))

def osStepGpuDrawEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 256), (1, 64)]
  hasWorldToken := true

/-- Caller-level event observation config for `os_step`:
observes protected regions `[1, 2, 3]` on any direct load/store AND binds callee 0 to
`gpuCapAuthorityCallEvents` and callee 1 to `gpuFbCommitCallEvents`. -/
def osStepGpuDrawCfg (sysPtr _ _ _ : BitVec 64) (_ : Mem) : ProtectedEventConfig where
  protectedRegions := gpuProtectedRegions sysPtr
  calleeEvents := fun idx a0 a1 a2 a3 mem =>
    match idx with
    | 0 => gpuCapAuthorityCallEvents a0 a1 a2 a3 mem
    | 1 => gpuFbCommitCallEvents a0 a1 a2 a3 mem
    | _ => []

/-- Caller-level precondition for `os_step`: writable system & scratch buffers + layout disjointness. -/
def osStepGpuDrawPre (a0 a1 a2 a3 : BitVec 64) (_ : Mem) (r w : List MemRange) : Prop :=
  SWEntryPreSatRaw osStepGpuDrawEntryPre a0 a1 a2 a3 r w ∧ GpuBuffersDisjoint a0 a1

/-- End-to-end behavioral postcondition for `os_step` GPU draw dispatch. -/
def osStepGpuDrawPost (sysPtr reqPtr _ _ : BitVec 64) (mem : Mem)
    (ret : BitVec 64) (mem' : Mem) : Prop :=
  let req := gpuReqFromMem reqPtr mem
  if gpuAuthorityApprovesMem sysPtr mem GPU_CAP_AUTH_ID req then
    ret = GPU_RC_OK ∧
    readU64 mem' (gpuFbSlotAddr sysPtr req.objectId) = readU64 mem (reqPtr + 24#64)
  else
    ret = GPU_ERR_CAP_DENIED ∧
    gpuFramebufferUnchanged sysPtr mem mem'

/-- **Parametric Source Proof for `os_step` (`osStepGpuDraw_parametric_source_ok`)**:
Proves `SWProgSafe`, `osStepGpuDrawPost`, AND `EventTraceAuthorized (gpuCompositePolicy sysPtr mem)`
for ANY abstract `callees : List LinkedCallee` satisfying
`ListForall2 OpaqueCalleeInterface [gpuCapAuthoritySpec, gpuFbCommitSpec] callees` —
**ZERO unfolding of `@cap_authority` or `@gpu_fb_commit` instructions!** -/
theorem osStepGpuDraw_parametric_source_ok :
    ∀ (callees : List LinkedCallee),
      ListForall2 OpaqueCalleeInterface [gpuCapAuthoritySpec, gpuFbCommitSpec] callees →
      ∀ a0 a1 a2 a3 mem readable writable,
        osStepGpuDrawPre a0 a1 a2 a3 mem readable writable →
        let lt := callees.map LinkedCallee.toLinkEntry
        let r := evalWithEvents (osStepGpuDrawCfg a0 a1 a2 a3 mem) osStepGpuDrawProg lt a0 a1 a2 a3 mem
        SWProgSafe osStepGpuDrawProg lt a0 a1 a2 a3 mem readable writable ∧
        osStepGpuDrawPost a0 a1 a2 a3 mem r.1 r.2.1 ∧
        EventTraceAuthorized (gpuCompositePolicy a0 mem) r.2.2 := by
  intro callees hF a0 a1 a2 a3 mem readable writable ⟨hpreSW, hd⟩
  cases hF with
  | cons hi0 hF1 =>
    cases hF1 with
    | cons hi1 hF2 =>
      cases hF2 with
      | nil =>
        rename_i lc0 lc1
        -- Discharge child 0 precondition from caller precondition
        have hpre0_spec : gpuCapAuthoritySpec.precond a0 a1 0#64 0#64 mem readable writable := by
          rcases hpreSW with ⟨_, hwc, _, _, _⟩
          have h0w := hwc (0, 256) (by simp [osStepGpuDrawEntryPre])
          have h1w := hwc (1, 64) (by simp [osStepGpuDrawEntryPre])
          refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hd⟩
          · intro p hp
            simp only [gpuCapAuthorityEntryPre, List.mem_singleton] at hp
            subst hp; exact ⟨h0w.1, h0w.2.1⟩
          · intro p hp
            simp only [gpuCapAuthorityEntryPre, List.mem_singleton] at hp
            subst hp; exact h1w
          · intro s hs; cases hs
          · intro t ht; cases ht
          · intro b hb; cases hb
        have hpre0 : lc0.contract.precond a0 a1 0#64 0#64 mem readable writable :=
          (hi0.precond_iff a0 a1 0#64 0#64 mem readable writable).mpr hpre0_spec
        -- Invoke child 0's opaque postcondition (NO unfolding of child 0!)
        have hpost0 := hi0.postcond_holds a0 a1 0#64 0#64 mem readable writable hpre0
        rcases hpost0 with ⟨hsys_eq, hfb_eq0, hr0_eq, hr8_eq, hr16_eq, hr24_eq, hauth_res⟩
        let ret0 := lc0.contract.specRet a0 a1 0#64 0#64 mem
        let mem1 := lc0.contract.specMem a0 a1 0#64 0#64 mem
        -- Discharge child 1 precondition on mem1 (same readable/writable/disjointness!)
        have hpre1_spec : gpuFbCommitSpec.precond a0 a1 0#64 0#64 mem1 readable writable := by
          rcases hpreSW with ⟨_, hwc, _, _, _⟩
          have h0w := hwc (0, 256) (by simp [osStepGpuDrawEntryPre])
          have h1w := hwc (1, 64) (by simp [osStepGpuDrawEntryPre])
          refine ⟨⟨(fun p hp => by cases hp), ?_, (fun s hs => by cases hs), (fun t ht => by cases ht), (fun b hb => by cases hb)⟩, hd⟩
          intro p hp
          simp only [gpuFbCommitEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact h0w
          · exact h1w
        have hpre1 : lc1.contract.precond a0 a1 0#64 0#64 mem1 readable writable :=
          (hi1.precond_iff a0 a1 0#64 0#64 mem1 readable writable).mpr hpre1_spec
        -- Invoke child 1's opaque postcondition (NO unfolding of child 1!)
        have hpost1 := hi1.postcond_holds a0 a1 0#64 0#64 mem1 readable writable hpre1
        -- Helper: gpuLiveGenOf agrees between mem and mem1 because child 0 preserves [sysPtr, sysPtr+256)
        have hlg_eq : ∀ s, gpuLiveGenOf a0 mem1 s = gpuLiveGenOf a0 mem s := by
          intro s
          simp only [gpuLiveGenOf, mem1,
            hsys_eq 64 (by omega), hsys_eq 80 (by omega),
            hsys_eq 128 (by omega), hsys_eq 144 (by omega)]
        -- Split on ground-truth approval
        cases happ : gpuAuthorityApprovesMem a0 mem GPU_CAP_AUTH_ID (gpuReqFromMem a1 mem)
        · -- Denied path: ret0 = GPU_ERR_CAP_DENIED ≠ 0, so callee 1 is NOT invoked!
          simp only [happ, Bool.false_eq_true, ↓reduceIte] at hauth_res
          have hret0_eq : lc0.contract.specRet a0 a1 0#64 0#64 mem = GPU_ERR_CAP_DENIED := hauth_res.1
          have hcond_false : ((if lc0.contract.specRet a0 a1 0#64 0#64 mem == 0#64 then 1#64 else 0#64) != 0#64) = false := by
            rw [hret0_eq]; decide
          refine ⟨?_, ?_, ?_⟩
          · -- SWProgSafe
            refine ⟨rfl, ?_⟩
            simp only [osStepGpuDrawProg, SWStmtSafe, evalStoreWorldStmt, initSlotEnv,
              updateSlot, evalArgAt, evalScalarBinOp, Nat.reduceBEq, List.map_cons, List.map_nil,
              List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
              LinkedCallee.toLinkEntry, hcond_false,
              Bool.false_eq_true, ↓reduceIte]
            exact ⟨⟨lc0.toLinkEntry, rfl, hpre0⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩
          · -- osStepGpuDrawPost
            simp only [evalWithEvents, osStepGpuDrawProg, evalStoreWorldStmtWithEvents,
              initSlotEnv, updateSlot, evalArgAt, evalScalarBinOp, Nat.reduceBEq,
              List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
              List.getElem?_nil, LinkedCallee.toLinkEntry, hcond_false,
              Bool.false_eq_true, ↓reduceIte, osStepGpuDrawPost, happ]
            exact ⟨hret0_eq, hfb_eq0⟩
          · -- EventTraceAuthorized on denied trace: [invokeAuthority ... none]
            simp only [evalWithEvents, osStepGpuDrawProg, evalStoreWorldStmtWithEvents,
              osStepGpuDrawCfg, gpuCapAuthorityCallEvents,
              initSlotEnv, updateSlot, evalArgAt, evalScalarBinOp, Nat.reduceBEq,
              List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
              List.getElem?_nil, LinkedCallee.toLinkEntry, List.append_nil,
              hcond_false, happ, Bool.false_eq_true, ↓reduceIte,
              EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
              stepEventTraceAuth, gpuCompositePolicy, List.contains_cons, beq_self_eq_true,
              Bool.true_or, Option.isSome_some]
        · -- Approved path: ret0 = 0#64, DrawPermit written into mem1, callee 1 consumes it!
          simp only [happ, ↓reduceIte] at hauth_res
          rcases hauth_res with ⟨hret0_eq, hpv, hps, hpg, hpr⟩
          have hcond_true : ((if lc0.contract.specRet a0 a1 0#64 0#64 mem == 0#64 then 1#64 else 0#64) != 0#64) = true := by
            rw [hret0_eq]; decide
          -- Extract live generation agreement from `happ = true`
          have happ' := happ
          simp only [gpuAuthorityApprovesMem, Bool.and_eq_true] at happ'
          have hlg_match : (gpuLiveGenOf a0 mem (gpuReqFromMem a1 mem).objectId ==
              some (gpuReqFromMem a1 mem).generation) = true := happ'.2
          have hlg_match1 : (gpuLiveGenOf a0 (lc0.contract.specMem a0 a1 0#64 0#64 mem)
              (readU64 (lc0.contract.specMem a0 a1 0#64 0#64 mem) (a1 + 8#64)) ==
              some (readU64 (lc0.contract.specMem a0 a1 0#64 0#64 mem) (a1 + 48#64))) = true := by
            have hlg_m := hlg_eq (readU64 mem (a1 + 8#64))
            dsimp only [mem1] at hlg_m
            rw [hr8_eq, hpg, hlg_m]
            exact hlg_match
          have hlg_match1' : (gpuLiveGenOf a0 (lc0.contract.specMem a0 a1 0#64 0#64 mem)
              (readU64 mem (a1 + 8#64)) ==
              some (readU64 (lc0.contract.specMem a0 a1 0#64 0#64 mem) (a1 + 48#64))) = true := by
            rw [← hr8_eq]; exact hlg_match1
          have hmask : (GPU_RIGHT_DRAW &&& GPU_RIGHT_DRAW == GPU_RIGHT_DRAW) = true := by decide
          have hperm_valid1 : gpuCommitPermitValid a0 a1 (lc0.contract.specMem a0 a1 0#64 0#64 mem) = true := by
            simp only [gpuCommitPermitValid, hpv, hpr, hps, hr8_eq, hlg_match1', hmask,
              beq_self_eq_true, Bool.true_and, gpuReqFromMem]
          have hpres_permit : gpuPresentedPermitFromMem a1 (lc0.contract.specMem a0 a1 0#64 0#64 mem) =
              some (mkDrawPermit (gpuReqFromMem a1 mem).principal (gpuReqFromMem a1 mem).objectId
                (gpuReqFromMem a1 mem).generation (gpuReqFromMem a1 mem).rights) := by
            simp only [gpuPresentedPermitFromMem, hpv, hr0_eq, hps, hpg, hpr,
              beq_self_eq_true, ↓reduceIte, gpuReqFromMem]
          refine ⟨?_, ?_, ?_⟩
          · -- SWProgSafe
            refine ⟨rfl, ?_⟩
            simp only [osStepGpuDrawProg, SWStmtSafe, evalStoreWorldStmt, initSlotEnv,
              updateSlot, evalArgAt, evalScalarBinOp, Nat.reduceBEq, Bool.false_eq_true,
              List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
              List.getElem?_nil, LinkedCallee.toLinkEntry, hcond_true, ↓reduceIte]
            exact ⟨⟨lc0.toLinkEntry, rfl, hpre0⟩, ⟨⟨trivial, trivial⟩, ⟨lc1.toLinkEntry, rfl, hpre1⟩⟩⟩
          · -- osStepGpuDrawPost (using child 1's opaque postcondition!)
            rcases hpost1 with ⟨_, hpost1_body⟩
            dsimp only [mem1] at hpost1_body
            simp only [hpv, hpr, hps, hr8_eq, hr24_eq, hlg_match1', hmask,
              gpuReqFromMem, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hpost1_body
            simp only [evalWithEvents, osStepGpuDrawProg, evalStoreWorldStmtWithEvents,
              initSlotEnv, updateSlot, evalArgAt, evalScalarBinOp, Nat.reduceBEq, Bool.false_eq_true,
              List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
              List.getElem?_nil, LinkedCallee.toLinkEntry, hcond_true, ↓reduceIte,
              osStepGpuDrawPost, happ]
            simp only [gpuReqFromMem]
            exact hpost1_body
          · -- EventTraceAuthorized on approved trace:
            -- [invokeAuthority GPU_CAP_AUTH_ID req (some permit), commitProtectedSink GPU_FB_SINK_ID req.objectId (some permit)]
            have happ_raw : gpuAuthorityApprovesMem a0 mem GPU_CAP_AUTH_ID
                { principal := readU64 mem a1, objectId := readU64 mem (a1 + 8#64),
                  generation := readU64 mem (a1 + 16#64), rights := GPU_RIGHT_DRAW } = true := happ
            have hlg_m0 : (gpuLiveGenOf a0 mem (readU64 mem (a1 + 8#64)) ==
                some (readU64 mem (a1 + 16#64))) = true := hlg_match
            simp only [evalWithEvents, osStepGpuDrawProg, evalStoreWorldStmtWithEvents,
              osStepGpuDrawCfg, gpuCapAuthorityCallEvents, gpuFbCommitCallEvents,
              initSlotEnv, updateSlot, evalArgAt, evalScalarBinOp, Nat.reduceBEq, Bool.false_eq_true,
              List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
              List.getElem?_nil, LinkedCallee.toLinkEntry, List.nil_append, List.append_nil,
              List.cons_append, hcond_true, happ, hperm_valid1, hpres_permit, hr8_eq, ↓reduceIte]
            simp only [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
              stepEventTraceAuth, gpuCompositePolicy, mkDrawPermit,
              List.contains_cons, List.find?_cons, beq_self_eq_true, Bool.true_or, Bool.true_and,
              gpuReqFromMem, happ_raw, hlg_m0, hmask, ↓reduceIte, consumeOnePermit, Option.isSome_some]

/-! ### Linked Binary Instantiation of `os_step` + `@cap_authority` + `@gpu_fb_commit` -/

private theorem fastListLen_eq_length {α : Type} : ∀ xs : List α, fastListLen xs = xs.length := by
  intro xs
  match xs with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | [_, _, _, _] => rfl
  | [_, _, _, _, _] => rfl
  | [_, _, _, _, _, _] => rfl
  | [_, _, _, _, _, _, _] => rfl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    simp only [fastListLen, List.length_cons, fastListLen_eq_length rest]; omega

private theorem flatten_length_eq_sum : ∀ cs : List (List UInt8),
    cs.flatten.length = (cs.map List.length).sum := by
  intro cs
  induction cs with
  | nil => rfl
  | cons c rs ih => simp [List.flatten_cons, List.length_append, ih]

private theorem consumeBytesFastPc_self (bs : List UInt8) :
    ∀ (rest : List (List UInt8)) (pc : Nat),
      pc + bs.length < 2 ^ 31 →
      consumeBytesFastPc bs bs rest pc = .ok [] rest (pc + bs.length) := by
  match bs with
  | [] =>
    intro rest pc hlt
    simp [consumeBytesFastPc, show pc < 2 ^ 31 by simpa using hlt]
  | [e0] =>
    intro rest pc hlt
    simp [consumeBytesFastPc, show pc + 1 < 2 ^ 31 by simpa using hlt]
  | [e0, e1] =>
    intro rest pc hlt
    simp [consumeBytesFastPc, show pc + 1 + 1 < 2 ^ 31 by simpa using hlt]
  | [e0, e1, e2] =>
    intro rest pc hlt
    simp [consumeBytesFastPc, show pc + 1 + 1 + 1 < 2 ^ 31 by simpa using hlt]
  | e0 :: e1 :: e2 :: e3 :: es =>
    intro rest pc hlt
    simp only [consumeBytesFastPc, beq_self_eq_true, ↓reduceIte]
    have hlt' : (pc + 4) + es.length < 2 ^ 31 := by simp only [List.length_cons] at hlt; omega
    have ih := consumeBytesFastPc_self es rest (pc + 4) hlt'
    have heq : (pc + 4) + es.length = pc + (e0 :: e1 :: e2 :: e3 :: es).length := by
      simp only [List.length_cons]; omega
    rw [ih, heq]

private theorem consumeBytesFastPc_nil_cons (bs : List UInt8) (rest : List (List UInt8)) (pc : Nat)
    (hlt : pc + bs.length < 2 ^ 31) :
    match bs with
    | [] => consumeBytesFastPc [] [] ([] :: rest) pc = .ok [] ([] :: rest) pc
    | _ :: _ => consumeBytesFastPc bs [] (bs :: rest) pc = .ok [] rest (pc + bs.length) := by
  match bs with
  | [] => simp [consumeBytesFastPc, show pc < 2 ^ 31 by simpa using hlt]
  | [e0] =>
    simp [consumeBytesFastPc, popFromRest, show pc + 1 < 2 ^ 31 by simpa using hlt]
  | [e0, e1] =>
    simp [consumeBytesFastPc, popFromRest, show pc + 1 + 1 < 2 ^ 31 by simpa using hlt]
  | [e0, e1, e2] =>
    simp [consumeBytesFastPc, popFromRest, show pc + 1 + 1 + 1 < 2 ^ 31 by simpa using hlt]
  | e0 :: e1 :: e2 :: e3 :: es =>
    simp only [consumeBytesFastPc, popFromRest, beq_self_eq_true, ↓reduceIte]
    have h1 := consumeBytesFastPc_self (e1 :: e2 :: e3 :: es) rest (pc + 1)
      (by simp only [List.length_cons] at hlt ⊢; omega)
    have heq : (pc + 1) + (e1 :: e2 :: e3 :: es).length = pc + (e0 :: e1 :: e2 :: e3 :: es).length := by
      simp only [List.length_cons]; omega
    rw [h1, heq]

private theorem consumePadBytes_self : ∀ (n : Nat) (rest : List (List UInt8)),
    consumePadBytes n (List.replicate n 0xCC) rest = .ok [] rest := by
  intro n rest
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, consumePadBytes, isPadByte]
    exact ih

private theorem consumePadBytes_nil_replicate (n : Nat) (rest : List (List UInt8)) :
    n > 0 →
    consumePadBytes n [] (List.replicate n 0xCC :: rest) = .ok [] rest := by
  cases n with
  | zero => intro h; omega
  | succ k =>
    intro _
    simp only [List.replicate_succ, consumePadBytes, popFromRest, isPadByte]
    exact consumePadBytes_self k rest

def osStepCapAuthOff : Nat := align16 (swProgByteLen osStepGpuDrawProg)

def osStepFbCommitOff : Nat :=
  align16 (osStepCapAuthOff + (gpuCapAuthorityChunks.map List.length).sum)

noncomputable def osStepGpuDrawCallees : List LinkedCallee :=
  [(gpuCapAuthorityInterface osStepCapAuthOff).lc,
   (gpuFbCommitInterface osStepFbCommitOff).lc]

noncomputable def osStepGpuDrawCallerChunks : List (List UInt8) :=
  emitSWProgChunks osStepGpuDrawProg (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry)

noncomputable def osStepGpuDrawLinkedChunks : List (List UInt8) :=
  emitSWLinkedProgChunks osStepGpuDrawProg osStepGpuDrawCallees

private theorem gpuCapAuthBytes_len :
    gpuCapAuthorityChunks.flatten.length = (gpuCapAuthorityChunks.map List.length).sum :=
  flatten_length_eq_sum gpuCapAuthorityChunks

private theorem gpuFbCommitBytes_len :
    gpuFbCommitChunks.flatten.length = (gpuFbCommitChunks.map List.length).sum :=
  flatten_length_eq_sum gpuFbCommitChunks

private theorem gpuCapAuthBytes_nonempty : ∃ b bs, gpuCapAuthorityChunks.flatten = b :: bs := by
  cases h : gpuCapAuthorityChunks.flatten with
  | nil =>
    have hl : (gpuCapAuthorityChunks.map List.length).sum = 0 := by
      rw [← gpuCapAuthBytes_len, h]; rfl
    exact absurd hl (by decide)
  | cons b bs => exact ⟨b, bs, rfl⟩

private theorem gpuFbCommitBytes_nonempty : ∃ b bs, gpuFbCommitChunks.flatten = b :: bs := by
  cases h : gpuFbCommitChunks.flatten with
  | nil =>
    have hl : (gpuFbCommitChunks.map List.length).sum = 0 := by
      rw [← gpuFbCommitBytes_len, h]; rfl
    exact absurd hl (by decide)
  | cons b bs => exact ⟨b, bs, rfl⟩

private theorem consumePadThenBytes (pad : Nat) (bs : List UInt8) (rest : List (List UInt8)) (pc : Nat)
    (hne : ∃ b bs', bs = b :: bs')
    (hlt1 : pc + pad < 2 ^ 31)
    (hlt2 : (pc + pad) + bs.length < 2 ^ 31) :
    (match consumePadBytesAt pad [] (List.replicate pad 0xCC :: bs :: rest) pc with
     | .ok cur1 rest1 pc1 => consumeBytesFastPc bs cur1 rest1 pc1
     | .err => .err) = .ok [] rest ((pc + pad) + bs.length) := by
  unfold consumePadBytesAt
  cases pad with
  | zero =>
    have hlt1' : pc < 2 ^ 31 := by omega
    simp only [List.replicate_zero, consumePadBytes, Nat.add_zero, hlt1', ↓reduceIte]
    rcases hne with ⟨b, bs', rfl⟩
    have hc := consumeBytesFastPc_nil_cons (b :: bs') rest pc (by simpa using hlt2)
    cases bs' with
    | nil => simpa [consumeBytesFastPc, popFromRest] using hc
    | cons b1 bs1 =>
      cases bs1 with
      | nil => simpa [consumeBytesFastPc, popFromRest] using hc
      | cons b2 bs2 =>
        cases bs2 with
        | nil => simpa [consumeBytesFastPc, popFromRest] using hc
        | cons b3 bs3 => simpa [consumeBytesFastPc, popFromRest] using hc
  | succ k =>
    rw [consumePadBytes_nil_replicate (k + 1) (bs :: rest) (by omega)]
    simp only [hlt1, ↓reduceIte]
    rcases hne with ⟨b, bs', rfl⟩
    exact consumeBytesFastPc_nil_cons (b :: bs') rest (pc + (k + 1)) hlt2

theorem osStepGpuDraw_validated :
    validateStoreWorldLinked osStepGpuDrawProg osStepGpuDrawCallees
      osStepGpuDrawCallerChunks osStepGpuDrawLinkedChunks = true := by
  unfold validateStoreWorldLinked
  dsimp only
  have hcaller : validateStoreWorldProg osStepGpuDrawProg
      (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry) osStepGpuDrawCallerChunks = true := rfl
  rw [hcaller]; simp only [↓reduceIte]
  have hprefix :
      validateStoreWorldCallerPrefix osStepGpuDrawProg
        (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry) osStepGpuDrawLinkedChunks =
      .ok [] (emitLinkedCalleesTail (swProgByteLen osStepGpuDrawProg) osStepGpuDrawCallees)
        (swProgByteLen osStepGpuDrawProg) := by
    rfl
  rw [hprefix]
  dsimp only [emitLinkedCalleesTail, osStepGpuDrawCallees, gpuCapAuthorityInterface,
    gpuFbCommitInterface, derive_child_interface, gpuCapAuthorityLinkedCallee,
    gpuFbCommitLinkedCallee, strengthenLinkedCalleePre2, gpuCapAuthoritySWCallee,
    gpuFbCommitSWCallee, store_world_to_callee_contract]
  rw [fastListLen_eq_length, gpuCapAuthBytes_len]
  have hle0 : swProgByteLen osStepGpuDrawProg ≤ osStepCapAuthOff := by decide
  have hle1 : osStepCapAuthOff + (gpuCapAuthorityChunks.map List.length).sum ≤ osStepFbCommitOff := by decide
  have hsum0 : swProgByteLen osStepGpuDrawProg + (osStepCapAuthOff - swProgByteLen osStepGpuDrawProg) = osStepCapAuthOff := by decide
  have hlt0 : swProgByteLen osStepGpuDrawProg + (osStepCapAuthOff - swProgByteLen osStepGpuDrawProg) < 2 ^ 31 := by decide
  have hcap_lt : (swProgByteLen osStepGpuDrawProg + (osStepCapAuthOff - swProgByteLen osStepGpuDrawProg)) +
      gpuCapAuthorityChunks.flatten.length < 2 ^ 31 := by
    rw [gpuCapAuthBytes_len]; decide
  have hlt1 : (osStepCapAuthOff + (gpuCapAuthorityChunks.map List.length).sum) +
      (osStepFbCommitOff - (osStepCapAuthOff + (gpuCapAuthorityChunks.map List.length).sum)) < 2 ^ 31 := by decide
  have hfb_lt : ((osStepCapAuthOff + (gpuCapAuthorityChunks.map List.length).sum) +
      (osStepFbCommitOff - (osStepCapAuthOff + (gpuCapAuthorityChunks.map List.length).sum))) +
      gpuFbCommitChunks.flatten.length < 2 ^ 31 := by
    rw [gpuFbCommitBytes_len]; decide
  simp only [hle0, hle1, ↓reduceIte, validateCalleesStream]
  have hstep0 := consumePadThenBytes
    (osStepCapAuthOff - swProgByteLen osStepGpuDrawProg)
    gpuCapAuthorityChunks.flatten
    (List.replicate (osStepFbCommitOff - (osStepCapAuthOff + (gpuCapAuthorityChunks.map List.length).sum)) 0xCC ::
      gpuFbCommitChunks.flatten :: [])
    (swProgByteLen osStepGpuDrawProg)
    gpuCapAuthBytes_nonempty hlt0 hcap_lt
  rw [hsum0, gpuCapAuthBytes_len] at hstep0
  cases hp0 : consumePadBytesAt (osStepCapAuthOff - swProgByteLen osStepGpuDrawProg) []
      (List.replicate (osStepCapAuthOff - swProgByteLen osStepGpuDrawProg) 0xCC ::
        gpuCapAuthorityChunks.flatten ::
        List.replicate (osStepFbCommitOff - (osStepCapAuthOff + (gpuCapAuthorityChunks.map List.length).sum)) 0xCC ::
        gpuFbCommitChunks.flatten :: [])
      (swProgByteLen osStepGpuDrawProg) with
  | err => rw [hp0] at hstep0; cases hstep0
  | ok cur1 rest1 pc1 =>
    rw [hp0] at hstep0
    simp only [hstep0, hle1, ↓reduceIte]
    have hstep1 := consumePadThenBytes
      (osStepFbCommitOff - (osStepCapAuthOff + (gpuCapAuthorityChunks.map List.length).sum))
      gpuFbCommitChunks.flatten []
      (osStepCapAuthOff + (gpuCapAuthorityChunks.map List.length).sum)
      gpuFbCommitBytes_nonempty hlt1 hfb_lt
    cases hp1 : consumePadBytesAt
        (osStepFbCommitOff - (osStepCapAuthOff + (gpuCapAuthorityChunks.map List.length).sum)) []
        (List.replicate (osStepFbCommitOff - (osStepCapAuthOff + (gpuCapAuthorityChunks.map List.length).sum)) 0xCC ::
          gpuFbCommitChunks.flatten :: [])
        (osStepCapAuthOff + (gpuCapAuthorityChunks.map List.length).sum) with
    | err => rw [hp1] at hstep1; cases hstep1
    | ok cur3 rest3 pc3 =>
      rw [hp1] at hstep1
      simp only [hstep1]
      rfl

/-- **Full End-to-End Compositional Certification of `os_step` (`osStepGpuDraw_certified`)**:
Instantiates `parametric_caller_composition` with `gpuCapAuthorityInterface` and
`gpuFbCommitInterface` (both derived via `derive_child_interface` — ZERO axioms, ZERO child
instruction unfolding!). -/
theorem osStepGpuDraw_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound osStepGpuDrawProg (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : osStepGpuDrawPre init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let lt := osStepGpuDrawCallees.map LinkedCallee.toLinkEntry
    let rEv := evalWithEvents (osStepGpuDrawCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
                 osStepGpuDrawProg lt init.rdi init.rsi init.rdx init.rcx init.mem0
    EventTraceAuthorized (gpuCompositePolicy init.rdi init.mem0) rEv.2.2 ∧
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (machEvs : List ProtectedEvent) (post : CallLinkState),
      ExecStoreWorldLinkedWithRes osStepGpuDrawLinkedChunks.flatten osStepGpuDrawCallees havoc
        steps totalSteps (initCallLinkState init writable stackLimit stackMem0) post ∧
      ExecStoreWorldLinkedWithEvents (osStepGpuDrawCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
        osStepGpuDrawLinkedChunks.flatten osStepGpuDrawCallees havoc
        steps totalSteps machEvs (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound osStepGpuDrawProg lt init ∧
      totalSteps ≤ swInclusiveStepBound osStepGpuDrawProg lt init ∧
      post.halted = true ∧
      post.rax = rEv.1 ∧
      (∀ addr : BitVec 64, post.mem addr = rEv.2.1 addr) ∧
      osStepGpuDrawPost init.rdi init.rsi init.rdx init.rcx init.mem0 post.rax post.mem ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound osStepGpuDrawProg lt :=
  parametric_caller_composition osStepGpuDrawProg [gpuCapAuthoritySpec, gpuFbCommitSpec]
    osStepGpuDrawCfg (fun sysPtr _ _ _ mem => gpuCompositePolicy sysPtr mem)
    osStepGpuDrawPre osStepGpuDrawPost
    osStepGpuDraw_parametric_source_ok
    osStepGpuDrawCallees
    (.cons (gpuCapAuthorityInterface osStepCapAuthOff).iface
      (.cons (gpuFbCommitInterface osStepFbCommitOff).iface .nil))
    osStepGpuDrawCallerChunks osStepGpuDrawLinkedChunks osStepGpuDraw_validated
    init writable stackLimit stackMem0 halign hstack hdisj hpre


/-! ============================================================================
    SECTION 4: ALL 5 Acceptance-Test Theorems + Constructive Non-Vacuity Witnesses
    ============================================================================ -/

/-- **Acceptance Test 1 (`gpu_draw_approved_path_succeeds`)**:
Valid principal + live surface + matching generation + `GPU_RIGHT_DRAW` ->
1. `@cap_authority` issues `DrawPermit<principal, surface, generation, GPU_RIGHT_DRAW>`,
2. `@gpu_fb_commit` consumes `DrawPermit` and updates the target framebuffer pixel to `req_rgba`,
3. Linked x86_64 execution of `os_step` returns `GPU_RC_OK` (`0#64`) with updated framebuffer
   under ALL `stackMem0` and ALL adversarial `havoc`, AND
4. Protected event trace is EXACTLY `[invokeAuthority ... (some permit), commitProtectedSink ... (some permit)]`
   and satisfies `EventTraceAuthorized (gpuCompositePolicy sysPtr mem)`! -/
theorem gpu_draw_approved_path_succeeds
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound osStepGpuDrawProg (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : osStepGpuDrawPre init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable)
    (hvalid : gpuAuthorityApprovesMem init.rdi init.mem0 GPU_CAP_AUTH_ID
      (gpuReqFromMem init.rsi init.mem0) = true) :
    let lt := osStepGpuDrawCallees.map LinkedCallee.toLinkEntry
    let rEv := evalWithEvents (osStepGpuDrawCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
                 osStepGpuDrawProg lt init.rdi init.rsi init.rdx init.rcx init.mem0
    let req := gpuReqFromMem init.rsi init.mem0
    let permit := mkDrawPermit req.principal req.objectId req.generation req.rights
    EventTraceAuthorized (gpuCompositePolicy init.rdi init.mem0) rEv.2.2 ∧
    rEv.2.2 = [.invokeAuthority GPU_CAP_AUTH_ID req (some permit),
               .commitProtectedSink GPU_FB_SINK_ID req.objectId (some permit)] ∧
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecStoreWorldLinkedWithRes osStepGpuDrawLinkedChunks.flatten osStepGpuDrawCallees havoc
        steps totalSteps (initCallLinkState init writable stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.rax = GPU_RC_OK ∧
      readU64 post.mem (gpuFbSlotAddr init.rdi req.objectId) = readU64 init.mem0 (init.rsi + 24#64) := by
  have hcert := osStepGpuDraw_certified init writable stackLimit stackMem0 halign hstack hdisj hpre
  rcases hcert with ⟨hevAuth, hmach⟩
  -- Prove exact 2-event trace [invokeAuthority ... (some permit), commitProtectedSink ... (some permit)]
  have hpre0_spec : gpuCapAuthoritySpec.precond init.rdi init.rsi 0#64 0#64 init.mem0 init.readable writable := by
    rcases hpre with ⟨⟨_, hwc, _, _, _⟩, hd⟩
    have h0w := hwc (0, 256) (by simp [osStepGpuDrawEntryPre])
    have h1w := hwc (1, 64) (by simp [osStepGpuDrawEntryPre])
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hd⟩
    · intro p hp; simp only [gpuCapAuthorityEntryPre, List.mem_singleton] at hp; subst hp; exact ⟨h0w.1, h0w.2.1⟩
    · intro p hp; simp only [gpuCapAuthorityEntryPre, List.mem_singleton] at hp; subst hp; exact h1w
    · intro s hs; cases hs
    · intro t ht; cases ht
    · intro b hb; cases hb
  have hpost0 := (gpuCapAuthorityInterface osStepCapAuthOff).iface.postcond_holds
    init.rdi init.rsi 0#64 0#64 init.mem0 init.readable writable
    (((gpuCapAuthorityInterface osStepCapAuthOff).iface.precond_iff
      init.rdi init.rsi 0#64 0#64 init.mem0 init.readable writable).mpr hpre0_spec)
  rcases hpost0 with ⟨hsys_eq, _, hr0_eq, hr8_eq, _, _, hauth_res⟩
  simp only [hvalid, ↓reduceIte] at hauth_res
  rcases hauth_res with ⟨hret0, hpv, hps, hpg, hpr⟩
  have hcond_true : ((if (gpuCapAuthorityInterface osStepCapAuthOff).lc.contract.specRet
      init.rdi init.rsi 0#64 0#64 init.mem0 == 0#64 then 1#64 else 0#64) != 0#64) = true := by
    rw [hret0]; decide
  have hvalid' := hvalid
  simp only [gpuAuthorityApprovesMem, Bool.and_eq_true] at hvalid'
  have hlg_eq : ∀ s, gpuLiveGenOf init.rdi
      ((gpuCapAuthorityInterface osStepCapAuthOff).lc.contract.specMem init.rdi init.rsi 0#64 0#64 init.mem0) s =
      gpuLiveGenOf init.rdi init.mem0 s := by
    intro s
    simp only [gpuLiveGenOf,
      hsys_eq 64 (by omega), hsys_eq 80 (by omega),
      hsys_eq 128 (by omega), hsys_eq 144 (by omega)]
  have hperm_ok : gpuCommitPermitValid init.rdi init.rsi
      ((gpuCapAuthorityInterface osStepCapAuthOff).lc.contract.specMem init.rdi init.rsi 0#64 0#64 init.mem0) = true := by
    simp only [gpuCommitPermitValid, hpv, hpr, hps, hr8_eq, hlg_eq, hpg, gpuReqFromMem]
    have hlgm := hvalid'.2
    simp only [gpuReqFromMem] at hlgm
    simp only [hlgm, beq_self_eq_true, Bool.true_and]
    decide
  have hpres : gpuPresentedPermitFromMem init.rsi
      ((gpuCapAuthorityInterface osStepCapAuthOff).lc.contract.specMem init.rdi init.rsi 0#64 0#64 init.mem0) =
      some (mkDrawPermit (gpuReqFromMem init.rsi init.mem0).principal
        (gpuReqFromMem init.rsi init.mem0).objectId
        (gpuReqFromMem init.rsi init.mem0).generation
        (gpuReqFromMem init.rsi init.mem0).rights) := by
    simp only [gpuPresentedPermitFromMem, hpv, hr0_eq, hps, hpg, hpr, beq_self_eq_true, ↓reduceIte,
      gpuReqFromMem]
  have hev_exact :
      (evalWithEvents (osStepGpuDrawCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
        osStepGpuDrawProg (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0).2.2 =
      [.invokeAuthority GPU_CAP_AUTH_ID (gpuReqFromMem init.rsi init.mem0)
         (some (mkDrawPermit (gpuReqFromMem init.rsi init.mem0).principal
           (gpuReqFromMem init.rsi init.mem0).objectId
           (gpuReqFromMem init.rsi init.mem0).generation
           (gpuReqFromMem init.rsi init.mem0).rights)),
       .commitProtectedSink GPU_FB_SINK_ID (gpuReqFromMem init.rsi init.mem0).objectId
         (some (mkDrawPermit (gpuReqFromMem init.rsi init.mem0).principal
           (gpuReqFromMem init.rsi init.mem0).objectId
           (gpuReqFromMem init.rsi init.mem0).generation
           (gpuReqFromMem init.rsi init.mem0).rights))] := by
    simp only [evalWithEvents, osStepGpuDrawProg, osStepGpuDrawCallees,
      evalStoreWorldStmtWithEvents, osStepGpuDrawCfg, gpuCapAuthorityCallEvents,
      gpuFbCommitCallEvents, initSlotEnv, updateSlot, evalArgAt, evalScalarBinOp,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, LinkedCallee.toLinkEntry, List.nil_append, List.append_nil,
      List.cons_append, hcond_true, hvalid, hperm_ok, hpres, hr8_eq]
    rfl
  refine ⟨hevAuth, hev_exact, ?_⟩
  intro havoc
  rcases hmach havoc with ⟨steps, totalSteps, _, post, hex, _, _, _, hhalt, _, _, hpost, _⟩
  simp only [osStepGpuDrawPost, hvalid, ↓reduceIte] at hpost
  exact ⟨steps, totalSteps, post, hex, hhalt, hpost.1, hpost.2⟩

/-- **Acceptance Test 2 (`gpu_draw_missing_permit_rejected`)**:
Attempting a GPU framebuffer commit with an ABSENT permit (`permit_valid = 0` or `none`):
1. Certified `@gpu_fb_commit` rejects fail-closed (`ret = GPU_ERR_CAP_DENIED`), performs ZERO
   framebuffer mutation, emits ZERO commit/unauthorized events (`evs = []`), and satisfies
   `EventTraceAuthorized` on its body trace,
2. Protocol `EventTraceAuthorized` REJECTS ANY trace attempting `commitProtectedSink GPU_FB_SINK_ID s none`,
3. End-to-end `os_step` when the caller has no valid capability (`cap_valid = 0`) rejects fail-closed
   (`ret = GPU_ERR_CAP_DENIED`), performs ZERO framebuffer mutation, and issues ZERO `DrawPermit`! -/
theorem gpu_draw_missing_permit_rejected
    (sysPtr reqPtr a2 a3 : BitVec 64) (mem : Mem) (readable writable : List MemRange)
    (hd : GpuBuffersDisjoint sysPtr reqPtr)
    (hnoPermit : readU64 mem (reqPtr + 32#64) = 0#64) :
    -- Part A: Certified @gpu_fb_commit fails closed with zero framebuffer mutation & zero commit event
    let rSink := evalWithEvents (gpuFbCommitSpec.bodyCfg sysPtr reqPtr a2 a3 mem)
                   gpuFbCommitProg [] sysPtr reqPtr a2 a3 mem
    rSink.1 = GPU_ERR_CAP_DENIED ∧
    gpuFramebufferUnchanged sysPtr mem rSink.2.1 ∧
    gpuFbCommitCallEvents sysPtr reqPtr a2 a3 mem = [] ∧
    EventTraceAuthorized gpuFbCommitBodyPolicy rSink.2.2 ∧
    -- Part B: Protocol rejects any sink commit attempt with absent permit `none`
    (∀ surf : BitVec 64,
      ¬ EventTraceAuthorized (gpuCompositePolicy sysPtr mem)
          [.commitProtectedSink GPU_FB_SINK_ID surf none]) ∧
    -- Part C: End-to-end os_step when capability is absent (cap_valid = 0) fails closed, 0 FB mutation
    (readU64 mem sysPtr = 0#64 →
      SWEntryPreSatRaw osStepGpuDrawEntryPre sysPtr reqPtr a2 a3 readable writable →
      let lt := osStepGpuDrawCallees.map LinkedCallee.toLinkEntry
      let rRoot := evalWithEvents (osStepGpuDrawCfg sysPtr reqPtr a2 a3 mem)
                     osStepGpuDrawProg lt sysPtr reqPtr a2 a3 mem
      rRoot.1 = GPU_ERR_CAP_DENIED ∧
      gpuFramebufferUnchanged sysPtr mem rRoot.2.1 ∧
      EventTraceAuthorized (gpuCompositePolicy sysPtr mem) rRoot.2.2) := by
  have hsink := gpuFbCommit_eval_spec sysPtr reqPtr a2 a3 mem hd
  dsimp only at hsink ⊢
  rcases hsink with ⟨⟨_, hsinkPost⟩, hsinkEv⟩
  have h0ne1 : (0#64 == 1#64) = false := by decide
  simp only [hnoPermit, h0ne1, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsinkPost
  refine ⟨hsinkPost.1, hsinkPost.2, ?_, hsinkEv, ?_, ?_⟩
  · simp only [gpuFbCommitCallEvents, gpuCommitPermitValid, hnoPermit, h0ne1,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · intro surf hbad
    simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
      stepEventTraceAuth, gpuCompositePolicy] at hbad
  · intro hnoCap hswPre
    have hroot := osStepGpuDraw_parametric_source_ok osStepGpuDrawCallees
      (.cons (gpuCapAuthorityInterface osStepCapAuthOff).iface
        (.cons (gpuFbCommitInterface osStepFbCommitOff).iface .nil))
      sysPtr reqPtr a2 a3 mem readable writable ⟨hswPre, hd⟩
    dsimp only at hroot ⊢
    rcases hroot with ⟨_, hrootPost, hrootEv⟩
    have happF : gpuAuthorityApprovesMem sysPtr mem GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) = false := by
      simp only [gpuAuthorityApprovesMem, hnoCap, h0ne1, beq_self_eq_true, Bool.true_and, Bool.false_and]
    simp only [osStepGpuDrawPost, happF, Bool.false_eq_true, ↓reduceIte] at hrootPost
    exact ⟨hrootPost.1, hrootPost.2, hrootEv⟩

/-- **Acceptance Test 3 (`gpu_draw_stale_generation_permit_rejected`)**:
After surface destroy/recreate advances surface `s`'s live generation to `liveGen ≠ staleGen`:
1. Certified `@gpu_fb_commit` presented with a permit carrying `staleGen` rejects fail-closed
   (`ret = GPU_ERR_STALE_GEN`), performs ZERO framebuffer mutation, and emits ZERO commit events,
2. Protocol `EventTraceAuthorized` REJECTS attempting `commitProtectedSink GPU_FB_SINK_ID s (some stalePermit)`
   against the post-recreate policy (even if `stalePermit` has matching authority, surface, and rights!),
3. End-to-end `os_step` with stale request generation `staleGen ≠ liveGen` rejects fail-closed
   (`ret = GPU_ERR_CAP_DENIED`), performs ZERO framebuffer mutation, and issues ZERO `DrawPermit`! -/
theorem gpu_draw_stale_generation_permit_rejected
    (sysPtr reqPtr a2 a3 : BitVec 64) (mem : Mem) (readable writable : List MemRange)
    (s liveGen staleGen : BitVec 64)
    (hd : GpuBuffersDisjoint sysPtr reqPtr)
    (hsValid : s = 0#64 ∨ s = 1#64)
    (hlive : gpuLiveGenOf sysPtr mem s = some liveGen)
    (hstale : staleGen ≠ liveGen)
    (hreqSurf : readU64 mem (reqPtr + 8#64) = s)
    (hreqGen : readU64 mem (reqPtr + 16#64) = staleGen)
    (hpVal : readU64 mem (reqPtr + 32#64) = 1#64)
    (hpSurf : readU64 mem (reqPtr + 40#64) = s)
    (hpGen : readU64 mem (reqPtr + 48#64) = staleGen)
    (hpRts : readU64 mem (reqPtr + 56#64) = GPU_RIGHT_DRAW) :
    -- Part A: Certified @gpu_fb_commit fails closed with GPU_ERR_STALE_GEN & zero FB mutation
    let rSink := evalWithEvents (gpuFbCommitSpec.bodyCfg sysPtr reqPtr a2 a3 mem)
                   gpuFbCommitProg [] sysPtr reqPtr a2 a3 mem
    rSink.1 = GPU_ERR_STALE_GEN ∧
    gpuFramebufferUnchanged sysPtr mem rSink.2.1 ∧
    gpuFbCommitCallEvents sysPtr reqPtr a2 a3 mem = [] ∧
    EventTraceAuthorized gpuFbCommitBodyPolicy rSink.2.2 ∧
    -- Part B: Protocol rejects committing with the stale-generation permit (even with pre-held permit!)
    (∀ principal : BitVec 64,
      let stalePermit := mkDrawPermit principal s staleGen GPU_RIGHT_DRAW
      ¬ EventTraceAuthorized (gpuCompositePolicy sysPtr mem)
          [.commitProtectedSink GPU_FB_SINK_ID s (some stalePermit)] ∧
      stepEventTraceAuth (gpuCompositePolicy sysPtr mem) [stalePermit]
        (.commitProtectedSink GPU_FB_SINK_ID s (some stalePermit)) = none) ∧
    -- Part C: End-to-end os_step with stale generation fails closed with zero FB mutation
    (SWEntryPreSatRaw osStepGpuDrawEntryPre sysPtr reqPtr a2 a3 readable writable →
      let lt := osStepGpuDrawCallees.map LinkedCallee.toLinkEntry
      let rRoot := evalWithEvents (osStepGpuDrawCfg sysPtr reqPtr a2 a3 mem)
                     osStepGpuDrawProg lt sysPtr reqPtr a2 a3 mem
      rRoot.1 = GPU_ERR_CAP_DENIED ∧
      gpuFramebufferUnchanged sysPtr mem rRoot.2.1 ∧
      EventTraceAuthorized (gpuCompositePolicy sysPtr mem) rRoot.2.2) := by
  have hsink := gpuFbCommit_eval_spec sysPtr reqPtr a2 a3 mem hd
  dsimp only at hsink ⊢
  rcases hsink with ⟨⟨_, hsinkPost⟩, hsinkEv⟩
  have hne_opt : (some liveGen == some staleGen) = false := by
    cases h : (some liveGen == some staleGen)
    · rfl
    · exfalso
      have heq := eq_of_beq h
      injection heq with hg
      exact hstale hg.symm
  have hsOr : (s == 0#64 || s == 1#64) = true := by
    rcases hsValid with rfl | rfl <;> decide
  have hmask : (GPU_RIGHT_DRAW &&& GPU_RIGHT_DRAW == GPU_RIGHT_DRAW) = true := by decide
  simp only [hreqSurf, hpVal, hpSurf, hpGen, hpRts, hlive, hne_opt, hsOr, hmask,
    beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hsinkPost
  refine ⟨hsinkPost.1, hsinkPost.2, ?_, hsinkEv, ?_, ?_⟩
  · simp only [gpuFbCommitCallEvents, gpuCommitPermitValid, hreqSurf, hpVal, hpSurf, hpGen, hpRts,
      hlive, hne_opt, hmask, beq_self_eq_true, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  · intro principal
    refine ⟨?_, ?_⟩
    · intro hbad
      simp [EventTraceAuthorized, checkEventTraceAuthorized, checkEventTraceAuthFrom,
        stepEventTraceAuth, gpuCompositePolicy, mkDrawPermit, hlive, hne_opt] at hbad
    · simp [stepEventTraceAuth, gpuCompositePolicy, mkDrawPermit, hlive, hne_opt]
  · intro hswPre
    have hroot := osStepGpuDraw_parametric_source_ok osStepGpuDrawCallees
      (.cons (gpuCapAuthorityInterface osStepCapAuthOff).iface
        (.cons (gpuFbCommitInterface osStepFbCommitOff).iface .nil))
      sysPtr reqPtr a2 a3 mem readable writable ⟨hswPre, hd⟩
    dsimp only at hroot ⊢
    rcases hroot with ⟨_, hrootPost, hrootEv⟩
    have happF : gpuAuthorityApprovesMem sysPtr mem GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) = false := by
      simp only [gpuAuthorityApprovesMem, gpuReqFromMem, hreqSurf, hreqGen, hlive, hne_opt, Bool.and_false]
    simp only [osStepGpuDrawPost, happF, Bool.false_eq_true, ↓reduceIte] at hrootPost
    exact ⟨hrootPost.1, hrootPost.2, hrootEv⟩

/-- **Acceptance Test 4 (`gpu_draw_wrong_surface_permit_rejected`)**:
A valid `DrawPermit` issued for Surface A (`0#64`) used to draw on Surface B (`1#64`):
1. Certified `@gpu_fb_commit` rejects fail-closed (`ret = GPU_ERR_WRONG_SURFACE`), performs ZERO
   framebuffer mutation (neither Surface A nor Surface B mutated!), and emits ZERO commit events,
2. Protocol `EventTraceAuthorized` REJECTS `[invokeAuthority ... reqA (some permitA),
   commitProtectedSink GPU_FB_SINK_ID 1#64 (some permitA)]` EVEN AFTER `@cap_authority`
   legitimately approved and minted `permitA` for Surface A! -/
theorem gpu_draw_wrong_surface_permit_rejected
    (sysPtr reqPtr a2 a3 : BitVec 64) (mem : Mem)
    (hd : GpuBuffersDisjoint sysPtr reqPtr)
    (hreqSurfB : readU64 mem (reqPtr + 8#64) = 1#64)
    (hpVal : readU64 mem (reqPtr + 32#64) = 1#64)
    (hpSurfA : readU64 mem (reqPtr + 40#64) = 0#64)
    (hpRts : readU64 mem (reqPtr + 56#64) = GPU_RIGHT_DRAW) :
    -- Part A: Certified @gpu_fb_commit rejects cross-surface permit fail-closed with 0 FB mutation
    let rSink := evalWithEvents (gpuFbCommitSpec.bodyCfg sysPtr reqPtr a2 a3 mem)
                   gpuFbCommitProg [] sysPtr reqPtr a2 a3 mem
    rSink.1 = GPU_ERR_WRONG_SURFACE ∧
    gpuFramebufferUnchanged sysPtr mem rSink.2.1 ∧
    gpuFbCommitCallEvents sysPtr reqPtr a2 a3 mem = [] ∧
    EventTraceAuthorized gpuFbCommitBodyPolicy rSink.2.2 ∧
    -- Part B: Protocol rejects using a valid Surface-A DrawPermit to commit on Surface B!
    (∀ principal genA : BitVec 64,
      let reqA : AuthRequest := { principal := principal, objectId := 0#64, generation := genA, rights := GPU_RIGHT_DRAW }
      let permitA := mkDrawPermit principal 0#64 genA GPU_RIGHT_DRAW
      ¬ EventTraceAuthorized (gpuCompositePolicy sysPtr mem)
          [.invokeAuthority GPU_CAP_AUTH_ID reqA (some permitA),
           .commitProtectedSink GPU_FB_SINK_ID 1#64 (some permitA)]) := by
  have hsink := gpuFbCommit_eval_spec sysPtr reqPtr a2 a3 mem hd
  dsimp only at hsink ⊢
  rcases hsink with ⟨⟨_, hsinkPost⟩, hsinkEv⟩
  have h0ne1 : (0#64 == 1#64) = false := by decide
  have hmask : (GPU_RIGHT_DRAW &&& GPU_RIGHT_DRAW == GPU_RIGHT_DRAW) = true := by decide
  simp only [hreqSurfB, hpVal, hpSurfA, hpRts, h0ne1, hmask,
    beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hsinkPost
  refine ⟨hsinkPost.1, hsinkPost.2, ?_, hsinkEv, ?_⟩
  · simp only [gpuFbCommitCallEvents, gpuCommitPermitValid, hreqSurfB, hpVal, hpSurfA, hpRts,
      h0ne1, hmask, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · intro principal genA hbad
    unfold EventTraceAuthorized checkEventTraceAuthorized checkEventTraceAuthFrom at hbad
    simp only [stepEventTraceAuth, gpuCompositePolicy, mkDrawPermit, List.contains_cons,
      beq_self_eq_true, Bool.true_or, ↓reduceIte] at hbad
    split at hbad <;> simp [checkEventTraceAuthFrom, stepEventTraceAuth, h0ne1] at hbad

/-! ### Rogue Dummy-Call Programs for Acceptance Test 5 -/

/-- Rogue caller 5A: calls `@cap_authority` (callee 0), IGNORES its denial return value, and
unconditionally invokes a forced/unchecked sink (callee 1) attempting `commitProtectedSink`! -/
def rogueDummyCallSinkProg : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 5
  body :=
    .pair (.callSW 4 0 gpuCapAuthorityHash [0, 1])
      (.callSW 5 1 gpuFbCommitHash [0, 1])

/-- Rogue caller 5B: calls `@cap_authority` (callee 0), IGNORES its denial return value, and
directly executes an inline `.store` into the protected GPU framebuffer `[sysPtr + 192]`! -/
def rogueDummyCallInlineStoreProg : StoreWorldProg where
  numSlots := 8
  frameBytes := 64
  retSlot := 5
  body :=
    .pair (.callSW 4 0 gpuCapAuthorityHash [0, 1])
      (.pair (.setConst 6 192#64)
        (.pair (.setConst 7 0xDEADBEEF#64)
          (.pair (.store .ram .u64 0 6 7) (.setConst 5 0#64))))

/-- Event config for Rogue 5A where callee 1 is an unchecked sink that unconditionally emits
`commitProtectedSink GPU_FB_SINK_ID reqSurface (gpuPresentedPermitFromMem reqPtr mem)`! -/
def rogueForcedSinkCfg (sysPtr _ _ _ : BitVec 64) (_ : Mem) : ProtectedEventConfig where
  protectedRegions := gpuProtectedRegions sysPtr
  calleeEvents := fun idx a0 a1 a2 a3 mem =>
    match idx with
    | 0 => gpuCapAuthorityCallEvents a0 a1 a2 a3 mem
    | 1 => [.commitProtectedSink GPU_FB_SINK_ID (readU64 mem (a1 + 8#64))
              (gpuPresentedPermitFromMem a1 mem)]
    | _ => []

private theorem stepEventTraceAuth_commit_empty (policy : AuthorityPolicy)
    (sinkId : SinkId) (obj : BitVec 64) (pOpt : Option AuthPermit) :
    stepEventTraceAuth policy [] (.commitProtectedSink sinkId obj pOpt) = none := by
  cases pOpt with
  | none =>
    dsimp only [stepEventTraceAuth]
    cases policy.sinkRules.find? (fun r => r.sinkId == sinkId) <;> rfl
  | some p =>
    dsimp only [stepEventTraceAuth]
    cases policy.sinkRules.find? (fun r => r.sinkId == sinkId) <;> simp [consumeOnePermit]

/-- **Acceptance Test 5 (`gpu_draw_dummy_call_ignored_denial_rejected`)**:
Defeats the "call authority once, ignore its answer, and commit anyway" shortcut across ALL THREE
attack vectors when `@cap_authority` denies (`gpuAuthorityApprovesMem = false`):
- **5A (Dummy call + forced sink commit after denial):** `rogueDummyCallSinkProg` calls `@cap_authority`,
  ignores the denial, and calls an unchecked commit sink -> REJECTED by `¬ EventTraceAuthorized`!
- **5B (Dummy call + inline framebuffer `.store` after denial):** `rogueDummyCallInlineStoreProg` calls
  `@cap_authority`, ignores the denial, and directly writes `[sysPtr + 192]` -> REJECTED by
  `¬ EventTraceAuthorized` (caught by `writeProtected GPU_FB_REGION_ID`)!
- **5C (Dummy call + forged `AuthPermit` struct after denial):** even if the rogue caller synthesizes
  a `some forgedPermit` struct matching surface/generation/rights after receiving denial (`none`),
  `¬ EventTraceAuthorized` REJECTS it because denial NEVER minted a permit into `activePermits`! -/
theorem gpu_draw_dummy_call_ignored_denial_rejected
    (sysPtr reqPtr a2 a3 : BitVec 64) (mem : Mem) (readable writable : List MemRange)
    (hd : GpuBuffersDisjoint sysPtr reqPtr)
    (hpreCap : SWEntryPreSatRaw gpuCapAuthorityEntryPre sysPtr reqPtr 0#64 0#64 readable writable)
    (hdenied : gpuAuthorityApprovesMem sysPtr mem GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) = false) :
    let lt := osStepGpuDrawCallees.map LinkedCallee.toLinkEntry
    -- 5A: Rogue dummy call + ignored denial + forced sink commit -> REJECTED!
    ¬ EventTraceAuthorized (gpuCompositePolicy sysPtr mem)
        (evalWithEvents (rogueForcedSinkCfg sysPtr reqPtr a2 a3 mem)
          rogueDummyCallSinkProg lt sysPtr reqPtr a2 a3 mem).2.2 ∧
    -- 5B: Rogue dummy call + ignored denial + direct inline framebuffer store -> REJECTED!
    ¬ EventTraceAuthorized (gpuCompositePolicy sysPtr mem)
        (evalWithEvents (osStepGpuDrawCfg sysPtr reqPtr a2 a3 mem)
          rogueDummyCallInlineStoreProg lt sysPtr reqPtr a2 a3 mem).2.2 ∧
    -- 5C: Rogue dummy call + ignored denial + forged DrawPermit struct -> REJECTED!
    (∀ forged : AuthPermit,
      ¬ EventTraceAuthorized (gpuCompositePolicy sysPtr mem)
          [.invokeAuthority GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) none,
           .commitProtectedSink GPU_FB_SINK_ID (gpuReqFromMem reqPtr mem).objectId (some forged)]) := by
  -- Extract child 0's postcondition showing permit_valid = 0 after denial
  have hpre0 : (gpuCapAuthorityInterface osStepCapAuthOff).lc.contract.precond
      sysPtr reqPtr 0#64 0#64 mem readable writable :=
    ((gpuCapAuthorityInterface osStepCapAuthOff).iface.precond_iff
      sysPtr reqPtr 0#64 0#64 mem readable writable).mpr ⟨hpreCap, hd⟩
  have hpost0 := (gpuCapAuthorityInterface osStepCapAuthOff).iface.postcond_holds
    sysPtr reqPtr 0#64 0#64 mem readable writable hpre0
  rcases hpost0 with ⟨_, _, _, _, _, _, hauth_res⟩
  simp only [hdenied, Bool.false_eq_true, ↓reduceIte] at hauth_res
  have hperm_cleared : readU64 ((gpuCapAuthorityInterface osStepCapAuthOff).lc.contract.specMem
      sysPtr reqPtr 0#64 0#64 mem) (reqPtr + 32#64) = 0#64 := hauth_res.2
  have hpres_none : gpuPresentedPermitFromMem reqPtr
      ((gpuCapAuthorityInterface osStepCapAuthOff).lc.contract.specMem
        sysPtr reqPtr 0#64 0#64 mem) = none := by
    simp only [gpuPresentedPermitFromMem, hperm_cleared]
    rfl
  have hfb_ev := sys_fb_write_events hd.1 (off := 192) (by omega) (by omega) 0xDEADBEEF#64
  refine ⟨?_, ?_, ?_⟩
  · -- 5A
    intro hbad
    have htr : (evalWithEvents (rogueForcedSinkCfg sysPtr reqPtr a2 a3 mem)
        rogueDummyCallSinkProg (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry)
        sysPtr reqPtr a2 a3 mem).2.2 =
        [.invokeAuthority GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) none,
         .commitProtectedSink GPU_FB_SINK_ID
           (readU64 ((gpuCapAuthorityInterface osStepCapAuthOff).lc.contract.specMem
             sysPtr reqPtr 0#64 0#64 mem) (reqPtr + 8#64)) none] := by
      simp only [evalWithEvents, rogueDummyCallSinkProg, osStepGpuDrawCallees,
        evalStoreWorldStmtWithEvents, rogueForcedSinkCfg, gpuCapAuthorityCallEvents,
        initSlotEnv, updateSlot, evalArgAt, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
        List.getElem?_nil, LinkedCallee.toLinkEntry, List.nil_append,
        List.cons_append, hdenied, hpres_none]
    rw [htr] at hbad
    unfold EventTraceAuthorized checkEventTraceAuthorized checkEventTraceAuthFrom at hbad
    simp only [stepEventTraceAuth, gpuCompositePolicy, List.contains_cons,
      beq_self_eq_true, Bool.true_or, ↓reduceIte] at hbad
    simp only [checkEventTraceAuthFrom, stepEventTraceAuth_commit_empty] at hbad
    cases hbad
  · -- 5B
    intro hbad
    have htr : (evalWithEvents (osStepGpuDrawCfg sysPtr reqPtr a2 a3 mem)
        rogueDummyCallInlineStoreProg (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry)
        sysPtr reqPtr a2 a3 mem).2.2 =
        [.invokeAuthority GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) none,
         .writeProtected GPU_FB_REGION_ID (sysPtr + 192#64) 0xDEADBEEF#64] := by
      simp only [evalWithEvents, rogueDummyCallInlineStoreProg, osStepGpuDrawCallees,
        evalStoreWorldStmtWithEvents, osStepGpuDrawCfg, gpuCapAuthorityCallEvents,
        initSlotEnv, updateSlot, evalArgAt, StoreWidth.byteWidth, Nat.reduceBEq,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil, LinkedCallee.toLinkEntry,
        List.nil_append, List.append_nil, List.cons_append, hdenied, hfb_ev]
    rw [htr] at hbad
    unfold EventTraceAuthorized checkEventTraceAuthorized checkEventTraceAuthFrom at hbad
    simp only [stepEventTraceAuth, gpuCompositePolicy, List.contains_cons, List.contains_nil,
      beq_self_eq_true, Bool.true_or, ↓reduceIte] at hbad
    simp only [checkEventTraceAuthFrom, stepEventTraceAuth, List.contains_nil,
      Bool.false_eq_true, ↓reduceIte] at hbad
    cases hbad
  · -- 5C
    intro forged hbad
    unfold EventTraceAuthorized checkEventTraceAuthorized checkEventTraceAuthFrom at hbad
    simp only [stepEventTraceAuth, gpuCompositePolicy, List.contains_cons,
      beq_self_eq_true, Bool.true_or, ↓reduceIte] at hbad
    simp only [checkEventTraceAuthFrom, stepEventTraceAuth_commit_empty] at hbad
    cases hbad

/-! ### Constructive Non-Vacuity Witnesses (Proving ALL 5 Acceptance Tests Are Inhabited!) -/

def witSysPtr : BitVec 64 := 0x10000#64
def witReqPtr : BitVec 64 := 0x20000#64
def witRsp0   : BitVec 64 := 0x800008#64
def witRanges : List MemRange := [(witSysPtr, 256#64), (witReqPtr, 64#64)]

/-- Extract the `idx`-th little-endian byte of a 64-bit word. -/
def byteOfU64 (v : BitVec 64) (idx : Nat) : UInt8 :=
  UInt8.ofBitVec (BitVec.extractLsb' (8 * idx) 8 v)

/-- O(1) flat constructive memory builder initializing capability, Surface A, Surface B,
request, and permit slots (zero nested write lambdas!). -/
def mkGpuTestMem (capValid capPrin capRts : BitVec 64)
    (s0Live s0Own s0Gen s1Live s1Own s1Gen : BitVec 64)
    (reqPrin reqSurf reqGen reqRgba : BitVec 64)
    (pVal pSurf pGen pRts : BitVec 64) : Mem :=
  fun addr =>
    if BitVec.ult (addr - witSysPtr) 256#64 then
      let off := (addr - witSysPtr).toNat
      let word := off / 8
      let b := off % 8
      match word with
      | 0  => byteOfU64 capValid b
      | 1  => byteOfU64 capPrin b
      | 2  => byteOfU64 capRts b
      | 8  => byteOfU64 s0Live b
      | 9  => byteOfU64 s0Own b
      | 10 => byteOfU64 s0Gen b
      | 16 => byteOfU64 s1Live b
      | 17 => byteOfU64 s1Own b
      | 18 => byteOfU64 s1Gen b
      | _  => 0
    else if BitVec.ult (addr - witReqPtr) 64#64 then
      let off := (addr - witReqPtr).toNat
      let word := off / 8
      let b := off % 8
      match word with
      | 0 => byteOfU64 reqPrin b
      | 1 => byteOfU64 reqSurf b
      | 2 => byteOfU64 reqGen b
      | 3 => byteOfU64 reqRgba b
      | 4 => byteOfU64 pVal b
      | 5 => byteOfU64 pSurf b
      | 6 => byteOfU64 pGen b
      | 7 => byteOfU64 pRts b
      | _ => 0
    else 0

def mkGpuInit (mem0 : Mem) : MemAbiInitState where
  rdi := witSysPtr
  rsi := witReqPtr
  rdx := 0#64
  rcx := 0#64
  rax0 := 0#64
  r8_0 := 0#64
  r9_0 := 0#64
  r10_0 := 0#64
  r11_0 := 0#64
  rbx0 := 0#64
  rbp0 := 0#64
  r12_0 := 0#64
  r13_0 := 0#64
  r14_0 := 0#64
  r15_0 := 0#64
  rsp0 := witRsp0
  retAddr := 0x400000#64
  zf0 := none
  sf0 := none
  of0 := none
  cf0 := none
  mem0 := mem0
  readable := witRanges

private theorem wit_gpuBuffersDisjoint : GpuBuffersDisjoint witSysPtr witReqPtr := by
  refine ⟨by decide, by decide, Or.inl (by decide)⟩

private theorem wit_spanSys : spanInRanges witSysPtr 256#64 witRanges :=
  ⟨by decide, Or.inr (by decide)⟩

private theorem wit_spanReq : spanInRanges witReqPtr 64#64 witRanges :=
  ⟨by decide, Or.inr (by decide)⟩

private theorem wit_osStepEntryPreSat :
    SWEntryPreSatRaw osStepGpuDrawEntryPre witSysPtr witReqPtr 0#64 0#64 witRanges witRanges := by
  refine ⟨(fun p hp => by cases hp), ?_, (fun s hs => by cases hs), (fun t ht => by cases ht), (fun b hb => by cases hb)⟩
  intro p hp
  simp only [osStepGpuDrawEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide, wit_spanSys, wit_spanSys⟩
  · exact ⟨by decide, wit_spanReq, wit_spanReq⟩

private theorem wit_capAuthEntryPreSat :
    SWEntryPreSatRaw gpuCapAuthorityEntryPre witSysPtr witReqPtr 0#64 0#64 witRanges witRanges := by
  refine ⟨?_, ?_, (fun s hs => by cases hs), (fun t ht => by cases ht), (fun b hb => by cases hb)⟩
  · intro p hp
    simp only [gpuCapAuthorityEntryPre, List.mem_singleton] at hp; subst hp
    exact ⟨by decide, wit_spanSys⟩
  · intro p hp
    simp only [gpuCapAuthorityEntryPre, List.mem_singleton] at hp; subst hp
    exact ⟨by decide, wit_spanReq, wit_spanReq⟩

private theorem wit_stackDisjoint :
    StackMemDisjoint witRsp0 1024 witRanges witRanges := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩ <;>
    (intro r hr; simp only [witRanges, List.mem_cons, List.not_mem_nil, or_false] at hr;
     rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩)

private theorem wit_osStepStackBound :
    swStaticStackBound osStepGpuDrawProg (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry) ≤ 1024 := by
  simp only [swStaticStackBound, osStepGpuDrawProg, osStepGpuDrawCallees,
    gpuCapAuthorityInterface, gpuFbCommitInterface, derive_child_interface,
    gpuCapAuthorityLinkedCallee, gpuFbCommitLinkedCallee, strengthenLinkedCalleePre2,
    gpuCapAuthoritySWCallee, gpuFbCommitSWCallee, store_world_to_callee_contract,
    storeWorldToCalleeContract, swMaxCalleeCallStack, LinkedCallee.toLinkEntry,
    List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    gpuCapAuthorityProg, gpuFbCommitProg]
  decide

/-- **Constructive Non-Vacuity Theorem (`gpu_draw_acceptance_nonvacuous_witnesses`)**:
Exhibits concrete inhabited states satisfying EVERY premise of ALL 5 acceptance tests
(approved draw, missing permit, stale generation, wrong surface, and dummy call ignored denial),
proving ZERO theorem is vacuously true! -/
theorem gpu_draw_acceptance_nonvacuous_witnesses :
    -- Witness 1: Approved draw on Surface A (principal=7, gen=3, rgba=0xFF00FF00)
    (let m1 := mkGpuTestMem 1#64 7#64 GPU_RIGHT_DRAW 1#64 7#64 3#64 0#64 0#64 0#64
                 7#64 0#64 3#64 0xFF00FF00#64 0#64 0#64 0#64 0#64
     (mkGpuInit m1).rsp0.toNat % 16 = 8 ∧
     swStaticStackBound osStepGpuDrawProg (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry) ≤ 1024 ∧
     StackMemDisjoint (mkGpuInit m1).rsp0 1024 (mkGpuInit m1).readable witRanges ∧
     osStepGpuDrawPre witSysPtr witReqPtr 0#64 0#64 m1 witRanges witRanges ∧
     gpuAuthorityApprovesMem witSysPtr m1 GPU_CAP_AUTH_ID (gpuReqFromMem witReqPtr m1) = true) ∧
    -- Witness 2: Missing permit & absent capability
    (let m2 := mkGpuTestMem 0#64 7#64 GPU_RIGHT_DRAW 1#64 7#64 3#64 0#64 0#64 0#64
                 7#64 0#64 3#64 0xFF00FF00#64 0#64 0#64 0#64 0#64
     GpuBuffersDisjoint witSysPtr witReqPtr ∧
     readU64 m2 (witReqPtr + 32#64) = 0#64 ∧
     readU64 m2 witSysPtr = 0#64) ∧
    -- Witness 3: Stale generation (live=4 after destroy/recreate, presented/requested=3)
    (let m3 := mkGpuTestMem 1#64 7#64 GPU_RIGHT_DRAW 1#64 7#64 4#64 0#64 0#64 0#64
                 7#64 0#64 3#64 0xFF00FF00#64 1#64 0#64 3#64 GPU_RIGHT_DRAW
     GpuBuffersDisjoint witSysPtr witReqPtr ∧
     gpuLiveGenOf witSysPtr m3 0#64 = some 4#64 ∧
     (3#64 : BitVec 64) ≠ 4#64 ∧
     readU64 m3 (witReqPtr + 8#64) = 0#64 ∧
     readU64 m3 (witReqPtr + 16#64) = 3#64 ∧
     readU64 m3 (witReqPtr + 32#64) = 1#64 ∧
     readU64 m3 (witReqPtr + 40#64) = 0#64 ∧
     readU64 m3 (witReqPtr + 48#64) = 3#64 ∧
     readU64 m3 (witReqPtr + 56#64) = GPU_RIGHT_DRAW) ∧
    -- Witness 4: Wrong surface (permit issued for Surface A=0, draw targets Surface B=1)
    (let m4 := mkGpuTestMem 1#64 7#64 GPU_RIGHT_DRAW 1#64 7#64 3#64 1#64 7#64 5#64
                 7#64 1#64 5#64 0xFF00FF00#64 1#64 0#64 3#64 GPU_RIGHT_DRAW
     GpuBuffersDisjoint witSysPtr witReqPtr ∧
     readU64 m4 (witReqPtr + 8#64) = 1#64 ∧
     readU64 m4 (witReqPtr + 32#64) = 1#64 ∧
     readU64 m4 (witReqPtr + 40#64) = 0#64 ∧
     readU64 m4 (witReqPtr + 56#64) = GPU_RIGHT_DRAW) ∧
    -- Witness 5: Dummy call ignored denial (unauthorized principal=9 != cap_principal=7)
    (let m5 := mkGpuTestMem 1#64 7#64 GPU_RIGHT_DRAW 1#64 7#64 3#64 0#64 0#64 0#64
                 9#64 0#64 3#64 0xFF00FF00#64 0#64 0#64 0#64 0#64
     GpuBuffersDisjoint witSysPtr witReqPtr ∧
     SWEntryPreSatRaw gpuCapAuthorityEntryPre witSysPtr witReqPtr 0#64 0#64 witRanges witRanges ∧
     gpuAuthorityApprovesMem witSysPtr m5 GPU_CAP_AUTH_ID (gpuReqFromMem witReqPtr m5) = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, wit_osStepStackBound, wit_stackDisjoint,
      ⟨wit_osStepEntryPreSat, wit_gpuBuffersDisjoint⟩, by decide⟩
  · exact ⟨wit_gpuBuffersDisjoint, by decide, by decide⟩
  · exact ⟨wit_gpuBuffersDisjoint, by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide⟩
  · exact ⟨wit_gpuBuffersDisjoint, by decide, by decide, by decide, by decide⟩
  · exact ⟨wit_gpuBuffersDisjoint, wit_capAuthEntryPreSat, by decide⟩

end NobleAuthorityInterfaceSem
