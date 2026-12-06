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

/-- Exact 64-bit register value in `%rax` written by `.storeBE` after its `bswap` instruction,
matching `nonCallStepEvents` on the decoded `.storeMem sw` x86_64 instruction. -/
def storeBEWrittenVal : StoreWidth → BitVec 64 → BitVec 64
  | .u8,  v => v
  | .u16, v => bswap16In64 v
  | .u32, v => bswap32Zext64 v
  | .u64, v => bswap64 v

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
     protectedWriteEvents cfg.protectedRegions addr sw.byteWidth (storeBEWrittenVal sw v))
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

/-- Prefix closure of `EventTraceAuthorized`: if a complete trace `evs1 ++ evs2` is authorized,
then EVERY prefix `evs1` is also authorized (no intermediate step ever violates policy). -/
theorem eventTraceAuthorized_prefix (policy : AuthorityPolicy)
    (evs1 evs2 : List ProtectedEvent)
    (h : EventTraceAuthorized policy (evs1 ++ evs2)) :
    EventTraceAuthorized policy evs1 := by
  unfold EventTraceAuthorized checkEventTraceAuthorized at h ⊢
  rw [checkEventTraceAuthFrom_append] at h
  cases h1 : checkEventTraceAuthFrom policy [] evs1 with
  | none => rw [h1] at h; simp at h
  | some _ => rfl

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

theorem execStoreWorldLinkedWithEvents_trans
    {cfg : ProtectedEventConfig} {linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {n1 t1 n2 t2 : Nat} {ev1 ev2 : List ProtectedEvent}
    {s0 s1 s2 : CallLinkState}
    (h1 : ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc n1 t1 ev1 s0 s1)
    (h2 : ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc n2 t2 ev2 s1 s2) :
    ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc (n1 + n2) (t1 + t2) (ev1 ++ ev2) s0 s2 := by
  induction h1 with
  | zero => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add, Nat.add_assoc, List.append_assoc]
    exact .step hs (ih h2)

theorem execStoreWorldLinkedWithEvents_single
    {cfg : ProtectedEventConfig} {linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {cost : Nat} {ev : List ProtectedEvent}
    {s0 s1 : CallLinkState}
    (h : StepStoreWorldLinkedWithEvents cfg linkedImage callees havoc cost ev s0 s1) :
    ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc 1 cost ev s0 s1 := by
  simpa using ExecStoreWorldLinkedWithEvents.step h (.zero s1)

/-- Arity invariance for `cfg.calleeEvents`: unused System V AMD64 argument registers
(indices `≥ e.contract.arity`, which hold arbitrary caller-saved bits at `call rel32`)
cannot affect the logged call-site protected events. -/
def CalleeEventsArityOk (cfg : ProtectedEventConfig) (linkTable : List LinkEntry) : Prop :=
  ∀ (idx : Nat) (e : LinkEntry),
    linkTable[idx]? = some e →
    ∀ (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) (mem : Mem),
      (0 < e.contract.arity → a0 = b0) →
      (1 < e.contract.arity → a1 = b1) →
      (2 < e.contract.arity → a2 = b2) →
      (3 < e.contract.arity → a3 = b3) →
      cfg.calleeEvents idx a0 a1 a2 a3 mem = cfg.calleeEvents idx b0 b1 b2 b3 mem

/-- Fuel determinism for a callee concrete executor: any two halting fuel budgets on identical
`(bytes, writable, init)` yield identical `MemAbiPostState`. -/
def CalleeExecFuelDet
    (execFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option MemAbiPostState) : Prop :=
  ∀ (bytes : List UInt8) (writable : List MemRange) (f1 f2 : Nat)
    (init : MemAbiInitState) (p1 p2 : MemAbiPostState),
    execFn bytes writable f1 init = some p1 →
    execFn bytes writable f2 init = some p2 →
    p1 = p2

theorem runSWLinkedConcreteDetInclusiveState_fuel_det
    (linkedImage : List UInt8) (callees : List LinkedCallee)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (havoc : Nat → CallerSavedHavoc) :
    ∀ (f1 f2 : Nat) (st p1 p2 : CallLinkState),
      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f1 st = some p1 →
      runSWLinkedConcreteDetInclusiveState linkedImage callees hres havoc f2 st = some p2 →
      p1 = p2 := by
  intro f1
  refine Nat.strongRecOn f1 ?_
  intro f1 ih f2 st p1 p2 h1 h2
  rw [runSWLinkedConcreteDetInclusiveState] at h1
  rw [runSWLinkedConcreteDetInclusiveState] at h2
  by_cases hh : st.halted = true
  · simp only [hh, ↓reduceIte, Option.some.injEq] at h1 h2
    exact h1.symm.trans h2
  · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1 h2
    cases hs : stepSWLinkedConcreteDetInclusiveWithHavoc linkedImage callees hres havoc st with
    | none => rw [hs] at h1; cases h1
    | some p =>
      rcases p with ⟨cost, st'⟩
      rw [hs] at h1 h2
      dsimp only at h1 h2
      split at h1
      · rename_i hc1
        split at h2
        · exact ih (f1 - cost) (by omega) (f2 - cost) st' p1 p2 h1 h2
        · cases h2
      · cases h1

private theorem option_map_det_of_eq {α β : Type} (f : α → β) {o1 o2 : Option α} {p1 p2 : β}
    (hdet : ∀ a1 a2, o1 = some a1 → o2 = some a2 → a1 = a2)
    (h1 : Option.map f o1 = some p1) (h2 : Option.map f o2 = some p2) :
    p1 = p2 := by
  cases ho1 : o1 with
  | none => rw [ho1] at h1; cases h1
  | some a1 =>
    rw [ho1] at h1; simp only [Option.map_some, Option.some.injEq] at h1
    cases ho2 : o2 with
    | none => rw [ho2] at h2; cases h2
    | some a2 =>
      rw [ho2] at h2; simp only [Option.map_some, Option.some.injEq] at h2
      have ha := hdet a1 a2 ho1 ho2
      rw [← h1, ← h2, ha]

theorem execSWLinkedCalleeInclusiveFn_fuel_det
    (callees : List LinkedCallee)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (stackLimit : Nat) :
    CalleeExecFuelDet (execSWLinkedCalleeInclusiveFn callees hres stackLimit) := by
  intro bytes writable f1 f2 init p1 p2 h1 h2
  unfold execSWLinkedCalleeInclusiveFn at h1 h2
  exact option_map_det_of_eq _ (fun a1 a2 ha1 ha2 =>
    runSWLinkedConcreteDetInclusiveState_fuel_det bytes callees hres _ f1 f2 _ a1 a2 ha1 ha2) h1 h2

/-- Deterministic functional mirror of `StepStoreWorldNonCall` (used to prove determinism and
disjointness from `callRel32` in O(N) linear cases instead of O(N^2)). -/
private def stepSWNonCallDet (code : List UInt8) (st : CallLinkState) : Option CallLinkState :=
  if st.halted then none
  else
    match decodeStoreWorldAt code st.pc with
    | some (.base .pushRbx, 1) =>
      some { st with
        rsp := st.rsp - 8#64,
        stackDepth := st.stackDepth + 8,
        maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8),
        savedRbx := st.rbx :: st.savedRbx,
        pc := st.pc + 1 }
    | some (.base .popRbx, 1) =>
      match st.savedRbx with
      | v :: rest =>
        some { st with
          rbx := v,
          rsp := st.rsp + 8#64,
          stackDepth := st.stackDepth - 8,
          savedRbx := rest,
          pc := st.pc + 1 }
      | [] => none
    | some (.base (.subRspImm32 imm), 7) =>
      some { st with
        rsp := st.rsp - BitVec.ofNat 64 imm,
        stackDepth := st.stackDepth + imm,
        stackAlloc := st.stackAlloc + imm,
        maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + imm),
        pc := st.pc + 7 }
    | some (.base (.addRspImm32 imm), 7) =>
      some { st with
        rsp := st.rsp + BitVec.ofNat 64 imm,
        stackDepth := st.stackDepth - imm,
        stackAlloc := st.stackAlloc - imm,
        pc := st.pc + 7 }
    | some (.base (.loadSlot r disp), 8) =>
      some { setSlotReg st r (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 disp)) with pc := st.pc + 8 }
    | some (.base (.storeSlot r disp), 8) =>
      some { st with
        stackMem := writeU64 st.stackMem (st.rsp + BitVec.ofNat 64 disp) (getSlotReg st r),
        pc := st.pc + 8 }
    | some (.base (.movabsRax imm), 10) => some { st with rax := imm, pc := st.pc + 10 }
    | some (.base .addRaxRcx, 3) => some { st with rax := st.rax + st.rcx, pc := st.pc + 3 }
    | some (.base .subRaxRcx, 3) => some { st with rax := st.rax - st.rcx, pc := st.pc + 3 }
    | some (.base .imulRaxRcx, 4) => some { st with rax := st.rax * st.rcx, pc := st.pc + 4 }
    | some (.base .andRaxRcx, 3) => some { st with rax := st.rax &&& st.rcx, pc := st.pc + 3 }
    | some (.base .orRaxRcx, 3) => some { st with rax := st.rax ||| st.rcx, pc := st.pc + 3 }
    | some (.base .xorRaxRcx, 3) => some { st with rax := st.rax ^^^ st.rcx, pc := st.pc + 3 }
    | some (.base .shlRaxCl, 3) => some { st with rax := st.rax <<< (st.rcx.toNat % 64), pc := st.pc + 3 }
    | some (.base .shrRaxCl, 3) => some { st with rax := st.rax >>> (st.rcx.toNat % 64), pc := st.pc + 3 }
    | some (.base .cmpRaxRcx, 3) => some { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }
    | some (.base .seteAl, 3) =>
      some { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if st.flags.zf then 1#64 else 0#64), pc := st.pc + 3 }
    | some (.base .setneAl, 3) =>
      some { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if !st.flags.zf then 1#64 else 0#64), pc := st.pc + 3 }
    | some (.base .setbAl, 3) =>
      some { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if st.flags.cf then 1#64 else 0#64), pc := st.pc + 3 }
    | some (.base .setbeAl, 3) =>
      some { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if st.flags.cf || st.flags.zf then 1#64 else 0#64), pc := st.pc + 3 }
    | some (.base .setlAl, 3) =>
      some { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if st.flags.sf != st.flags.of then 1#64 else 0#64), pc := st.pc + 3 }
    | some (.base .setleAl, 3) =>
      some { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if st.flags.zf || (st.flags.sf != st.flags.of) then 1#64 else 0#64), pc := st.pc + 3 }
    | some (.base .movzxRaxAl, 4) => some { st with rax := st.rax &&& 0xFF#64, pc := st.pc + 4 }
    | some (.base (.loadMem w), len) =>
      some { st with rax := readLoadWidth st.mem (st.rdi + st.rcx) w, pc := st.pc + len }
    | some (.storeMem w, len) =>
      some { st with mem := writeStoreWidth st.mem (st.rdi + st.rcx) w st.rax, pc := st.pc + len }
    | some (.bswap16Ax, 2) => some { st with rax := bswap16In64 st.rax, pc := st.pc + 2 }
    | some (.bswap32Eax, 2) => some { st with rax := bswap32Zext64 st.rax, pc := st.pc + 2 }
    | some (.bswap64Rax, 3) => some { st with rax := bswap64 st.rax, pc := st.pc + 3 }
    | some (.base .testRaxRax, 3) =>
      some { st with flags := { zf := st.rax == 0#64, sf := st.rax.msb, of := false, cf := false }, pc := st.pc + 3 }
    | some (.base (.jeRel32 disp), 6) =>
      let tgt : Int := if st.flags.zf then (st.pc + 6 : Int) + disp.toInt else (st.pc + 6 : Int)
      some { st with pc := tgt.toNat }
    | some (.base (.jaeRel32 disp), 6) =>
      let tgt : Int := if !st.flags.cf then (st.pc + 6 : Int) + disp.toInt else (st.pc + 6 : Int)
      some { st with pc := tgt.toNat }
    | some (.base (.jmpRel32 disp), 5) =>
      some { st with pc := ((st.pc + 5 : Int) + disp.toInt).toNat }
    | some (.base .xorEaxEax, 2) => some { st with rax := 0#64, pc := st.pc + 2 }
    | some (.base .incRax, 3) => some { st with rax := st.rax + 1#64, pc := st.pc + 3 }
    | some (.base .ret, 1) => some { st with rsp := st.rsp + 8#64, halted := true }
    | _ => none

private theorem stepStoreWorldNonCall_eq_det {code : List UInt8} {s0 s1 : CallLinkState}
    (h : StepStoreWorldNonCall code s0 s1) :
    stepSWNonCallDet code s0 = some s1 := by
  cases h with
  | popRbx hrun hdec hsaved _ _ =>
    unfold stepSWNonCallDet; rw [hrun, hdec, hsaved]; rfl
  | jeRel32 hrun hdec htarget =>
    unfold stepSWNonCallDet; rw [hrun, hdec]
    change some { s0 with pc := (if s0.flags.zf then (s0.pc + 6 : Int) + _ else (s0.pc + 6 : Int)).toNat, halted := false } = _
    rw [htarget, ← hrun]; rfl
  | jaeRel32 hrun hdec htarget =>
    unfold stepSWNonCallDet; rw [hrun, hdec]
    change some { s0 with pc := (if !s0.flags.cf then (s0.pc + 6 : Int) + _ else (s0.pc + 6 : Int)).toNat, halted := false } = _
    rw [htarget, ← hrun]; rfl
  | jmpRel32 hrun hdec htarget =>
    unfold stepSWNonCallDet; rw [hrun, hdec]
    change some { s0 with pc := ((s0.pc + 5 : Int) + _).toNat, halted := false } = _
    rw [htarget, ← hrun]; rfl
  | pushRbx hrun hdec _ | subRspImm32 hrun hdec _ | addRspImm32 hrun hdec _ _
  | loadSlot hrun hdec _ | storeSlot hrun hdec _ | movabsRax hrun hdec
  | addRaxRcx hrun hdec | subRaxRcx hrun hdec | imulRaxRcx hrun hdec
  | andRaxRcx hrun hdec | orRaxRcx hrun hdec | xorRaxRcx hrun hdec
  | shlRaxCl hrun hdec | shrRaxCl hrun hdec | cmpRaxRcx hrun hdec
  | seteAl hrun hdec | setneAl hrun hdec | setbAl hrun hdec | setbeAl hrun hdec
  | setlAl hrun hdec | setleAl hrun hdec | movzxRaxAl hrun hdec
  | loadMem hrun hdec _ | storeMem hrun hdec _ | bswap16Ax hrun hdec
  | bswap32Eax hrun hdec | bswap64Rax hrun hdec | testRaxRax hrun hdec
  | xorEaxEax hrun hdec | incRax hrun hdec | ret hrun hdec _ _ _ =>
    unfold stepSWNonCallDet; rw [hrun, hdec]; rfl

theorem stepStoreWorldNonCall_det {code : List UInt8} {s0 s1 s2 : CallLinkState}
    (h1 : StepStoreWorldNonCall code s0 s1)
    (h2 : StepStoreWorldNonCall code s0 s2) :
    s1 = s2 := by
  have e1 := stepStoreWorldNonCall_eq_det h1
  have e2 := stepStoreWorldNonCall_eq_det h2
  rw [e1] at e2
  exact Option.some.inj e2

private theorem stepStoreWorldNonCall_halted_false {code : List UInt8} {s0 s1 : CallLinkState}
    (h : StepStoreWorldNonCall code s0 s1) : s0.halted = false := by
  have e := stepStoreWorldNonCall_eq_det h
  cases hh : s0.halted with
  | false => rfl
  | true => unfold stepSWNonCallDet at e; rw [hh] at e; cases e

private theorem stepStoreWorldNonCall_not_call {code : List UInt8} {s0 s1 : CallLinkState}
    {disp : BitVec 32}
    (h : StepStoreWorldNonCall code s0 s1)
    (hdec : decodeStoreWorldAt code s0.pc = some (.base (.callRel32 disp), 5)) : False := by
  have e := stepStoreWorldNonCall_eq_det h
  have hrun := stepStoreWorldNonCall_halted_false h
  unfold stepSWNonCallDet at e; rw [hrun, hdec] at e; cases e

private theorem linkTargetsDistinctAux_not_mem_local {es : List LinkEntry} {seen : List Nat} {x : Nat}
    (h : linkTargetsDistinctAux es seen = true) (hx : x ∈ seen) :
    ∀ e ∈ es, e.targetOff ≠ x := by
  induction es generalizing seen with
  | nil => intro e he; cases he
  | cons a as ih =>
    simp only [linkTargetsDistinctAux, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨_, _⟩, hnot⟩, hrest⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · intro heq; subst heq
      have hc : seen.contains e.targetOff = true := List.contains_iff_mem.mpr hx
      rw [hc] at hnot; exact Bool.noConfusion hnot
    · exact ih hrest (List.mem_cons_of_mem _ hx) e hmem

private theorem linkTargetsDistinctAux_unique_idx :
    ∀ (es : List LinkEntry) (seen : List Nat) (i1 i2 : Nat) (e1 e2 : LinkEntry),
      linkTargetsDistinctAux es seen = true →
      es[i1]? = some e1 →
      es[i2]? = some e2 →
      e1.targetOff = e2.targetOff →
      i1 = i2 := by
  intro es
  induction es with
  | nil => intro _ _ _ _ _ _ h1; simp at h1
  | cons a as ih =>
    intro seen i1 i2 e1 e2 hwf h1 h2 hoff
    simp only [linkTargetsDistinctAux, Bool.and_eq_true] at hwf
    cases i1 with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h1; subst h1
      cases i2 with
      | zero => rfl
      | succ j2 =>
        simp only [List.getElem?_cons_succ] at h2
        have hne := linkTargetsDistinctAux_not_mem_local hwf.2 (List.mem_cons_self ..) e2 (List.mem_of_getElem? h2)
        exact absurd hoff.symm hne
    | succ j1 =>
      simp only [List.getElem?_cons_succ] at h1
      cases i2 with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h2; subst h2
        have hne := linkTargetsDistinctAux_not_mem_local hwf.2 (List.mem_cons_self ..) e1 (List.mem_of_getElem? h1)
        exact absurd hoff hne
      | succ j2 =>
        simp only [List.getElem?_cons_succ] at h2
        exact congrArg Nat.succ (ih (a.targetOff :: seen) j1 j2 e1 e2 hwf.2 h1 h2 hoff)

private theorem stepStoreWorldLinkedWithEvents_halted_false
    {cfg : ProtectedEventConfig} {linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {c : Nat} {ev : List ProtectedEvent} {s0 s1 : CallLinkState}
    (h : StepStoreWorldLinkedWithEvents cfg linkedImage callees havoc c ev s0 s1) :
    s0.halted = false := by
  cases h with
  | callerInstr hnc => exact stepStoreWorldNonCall_halted_false hnc
  | concreteCall hrun _ _ _ _ _ _ _ _ _ _ _ => exact hrun

/-- Single-step determinism of instruction-derived machine execution (`StepStoreWorldLinkedWithEvents`)
under distinct callee target offsets (`linkTableWellFormed`) and fuel-deterministic callee executors. -/
theorem stepStoreWorldLinkedWithEvents_det
    {cfg : ProtectedEventConfig} {linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {c1 c2 : Nat} {ev1 ev2 : List ProtectedEvent}
    {s0 s1 s2 : CallLinkState}
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hdet : ∀ lc ∈ callees, CalleeExecFuelDet lc.execFn)
    (h1 : StepStoreWorldLinkedWithEvents cfg linkedImage callees havoc c1 ev1 s0 s1)
    (h2 : StepStoreWorldLinkedWithEvents cfg linkedImage callees havoc c2 ev2 s0 s2) :
    ev1 = ev2 ∧ s1 = s2 := by
  cases h1 with
  | callerInstr hnc1 =>
    cases h2 with
    | callerInstr hnc2 =>
      exact ⟨rfl, stepStoreWorldNonCall_det hnc1 hnc2⟩
    | concreteCall _ hdec2 _ _ _ _ _ _ _ _ _ _ =>
      exact False.elim (stepStoreWorldNonCall_not_call hnc1 hdec2)
  | @concreteCall _ disp1 targetOff1 idx1 lc1 fuel1 peak1 cPost1
      _ hdec1 htarget1 hget1 hoff1 _ _ _ _ _ _ hexec1 =>
    cases h2 with
    | callerInstr hnc2 =>
      exact False.elim (stepStoreWorldNonCall_not_call hnc2 hdec1)
    | @concreteCall _ disp2 targetOff2 idx2 lc2 fuel2 peak2 cPost2
        _ hdec2 htarget2 hget2 hoff2 _ _ _ _ _ _ hexec2 =>
      rw [hdec1] at hdec2
      injection hdec2 with hpair
      injection hpair with hbase _
      injection hbase with hcall
      injection hcall with hdisp
      subst hdisp
      have ht_eq : targetOff1 = targetOff2 := by omega
      subst ht_eq
      have hget1m : (callees.map LinkedCallee.toLinkEntry)[idx1]? = some lc1.toLinkEntry := by
        rw [List.getElem?_map, hget1]; rfl
      have hget2m : (callees.map LinkedCallee.toLinkEntry)[idx2]? = some lc2.toLinkEntry := by
        rw [List.getElem?_map, hget2]; rfl
      have hidx : idx1 = idx2 :=
        linkTargetsDistinctAux_unique_idx (callees.map LinkedCallee.toLinkEntry) []
          idx1 idx2 lc1.toLinkEntry lc2.toLinkEntry hwf hget1m hget2m (hoff1.trans hoff2.symm)
      subst hidx
      rw [hget1] at hget2
      injection hget2 with hlc
      subst hlc
      have hcpost : cPost1 = cPost2 :=
        hdet lc1 (List.mem_of_getElem? hget1) lc1.calleeBytes s0.writable fuel1 fuel2 _ cPost1 cPost2
          hexec1.1 hexec2.1
      subst hcpost
      exact ⟨rfl, rfl⟩

/-- Halting determinism of `ExecStoreWorldLinkedWithEvents`: any two halting linked machine
executions from the same `s0` take the exact same steps and produce the exact same
instruction-derived machine event trace `evs1 = evs2` and final state `p1 = p2`! -/
theorem execStoreWorldLinkedWithEvents_halted_det
    {cfg : ProtectedEventConfig} {linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {n1 t1 n2 t2 : Nat} {evs1 evs2 : List ProtectedEvent}
    {s0 p1 p2 : CallLinkState}
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hdet : ∀ lc ∈ callees, CalleeExecFuelDet lc.execFn)
    (h1 : ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc n1 t1 evs1 s0 p1)
    (hhalt1 : p1.halted = true)
    (h2 : ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc n2 t2 evs2 s0 p2)
    (hhalt2 : p2.halted = true) :
    n1 = n2 ∧ evs1 = evs2 ∧ p1 = p2 := by
  induction h1 generalizing n2 t2 evs2 p2 with
  | zero st =>
    cases h2 with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | step hs2 _ =>
      have hfalse := stepStoreWorldLinkedWithEvents_halted_false hs2
      rw [hhalt1] at hfalse; cases hfalse
  | step hs1 _ ih =>
    cases h2 with
    | zero =>
      have hfalse := stepStoreWorldLinkedWithEvents_halted_false hs1
      rw [hhalt2] at hfalse; cases hfalse
    | step hs2 hrest2 =>
      rcases stepStoreWorldLinkedWithEvents_det hwf hdet hs1 hs2 with ⟨hev, hst⟩
      subst hev; subst hst
      rcases ih hhalt1 hrest2 hhalt2 with ⟨hn, hevs, hp⟩
      exact ⟨congrArg Nat.succ hn, congrArg (_ ++ ·) hevs, hp⟩

/-- Prefix determinism of `ExecStoreWorldLinkedWithEvents`: EVERY partial or halting machine
execution from `s0` produces an event trace that is a prefix of the unique halting trace `evsH`! -/
theorem execStoreWorldLinkedWithEvents_prefix_of_halting
    {cfg : ProtectedEventConfig} {linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {nH tH nA tA : Nat} {evsH evsA : List ProtectedEvent}
    {s0 pH pA : CallLinkState}
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hdet : ∀ lc ∈ callees, CalleeExecFuelDet lc.execFn)
    (hHalt : ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc nH tH evsH s0 pH)
    (hhaltH : pH.halted = true)
    (hAny : ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc nA tA evsA s0 pA) :
    ∃ suffix : List ProtectedEvent, evsH = evsA ++ suffix := by
  induction hAny generalizing nH tH evsH pH with
  | zero st => exact ⟨evsH, by simp⟩
  | step hsA _ ih =>
    cases hHalt with
    | zero =>
      have hfalse := stepStoreWorldLinkedWithEvents_halted_false hsA
      rw [hhaltH] at hfalse; cases hfalse
    | step hsH hrestH =>
      rcases stepStoreWorldLinkedWithEvents_det hwf hdet hsH hsA with ⟨hev, hst⟩
      subst hev; subst hst
      rcases ih hrestH hhaltH with ⟨suf, hsuf⟩
      exact ⟨suf, by rw [hsuf, List.append_assoc]⟩

/-- Universal trace-authorization lift: once ONE halting linked machine execution from `s0`
emits an authorized trace `evsH`, EVERY partial execution prefix from `s0` is authorized AND
EVERY halting execution from `s0` emits `evsH` and terminates in the exact same state `pH`! -/
theorem execStoreWorldLinkedWithEvents_all_traces_authorized
    {cfg : ProtectedEventConfig} {policy : AuthorityPolicy}
    {linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {nH tH : Nat} {evsH : List ProtectedEvent}
    {s0 pH : CallLinkState}
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hdet : ∀ lc ∈ callees, CalleeExecFuelDet lc.execFn)
    (hHalt : ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc nH tH evsH s0 pH)
    (hhaltH : pH.halted = true)
    (hAuth : EventTraceAuthorized policy evsH) :
    ∀ (nA tA : Nat) (evsA : List ProtectedEvent) (pA : CallLinkState),
      ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc nA tA evsA s0 pA →
      EventTraceAuthorized policy evsA ∧
      (pA.halted = true → evsA = evsH ∧ pA = pH) := by
  intro nA tA evsA pA hAny
  refine ⟨?_, ?_⟩
  · rcases execStoreWorldLinkedWithEvents_prefix_of_halting hwf hdet hHalt hhaltH hAny with ⟨suf, hsuf⟩
    rw [hsuf] at hAuth
    exact eventTraceAuthorized_prefix policy evsA suf hAuth
  · intro hhaltA
    rcases execStoreWorldLinkedWithEvents_halted_det hwf hdet hAny hhaltA hHalt hhaltH with ⟨_, hevs, hp⟩
    exact ⟨hevs, hp⟩

/-! ### General Instruction-Derived Machine-Event Refinement for ANY Validated `StoreWorldProg` -/

private theorem ev_popFromRest_sound (rest : List (List UInt8)) (b : UInt8)
    (bs : List UInt8) (rs : List (List UInt8))
    (h : popFromRest rest = .some b bs rs) :
    rest.flatten = b :: (bs ++ rs.flatten) := by
  induction rest with
  | nil => simp [popFromRest] at h
  | cons c r ih =>
    cases c with
    | nil => simpa [popFromRest] using ih h
    | cons x xs =>
      simp only [popFromRest, PopRes.some.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      simp

private theorem ev_consumeBytes_sound (expected : List UInt8) :
    ∀ (cur cur' : List UInt8) (rest rest' : List (List UInt8)),
      consumeBytes expected cur rest = .ok cur' rest' →
      cur ++ rest.flatten = expected ++ (cur' ++ rest'.flatten) := by
  induction expected with
  | nil =>
    intro cur cur' rest rest' h
    simp only [consumeBytes, ScanRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | cons e es ih =>
    intro cur cur' rest rest' h
    cases cur with
    | cons b bs =>
      simp only [consumeBytes] at h
      cases heq : (b == e) with
      | false => rw [heq] at h; cases h
      | true =>
        rw [heq] at h
        have hbe : b = e := eq_of_beq heq; subst hbe
        simpa [List.cons_append] using ih bs cur' rest rest' h
    | nil =>
      simp only [consumeBytes] at h
      cases hp : popFromRest rest with
      | none => rw [hp] at h; cases h
      | some b bs rs =>
        rw [hp] at h; dsimp only at h
        cases heq : (b == e) with
        | false => rw [heq] at h; cases h
        | true =>
          rw [heq] at h
          have hbe : b = e := eq_of_beq heq; subst hbe
          have hflat := ev_popFromRest_sound rest b bs rs hp
          simpa [hflat, List.cons_append] using ih bs cur' rs rest' h

private theorem ev_cursorMatches_consumeAt {code : List UInt8}
    {expected cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat}
    (hm : CursorMatches code cur rest pc)
    (h : consumeBytesAt expected cur rest pc = .ok cur' rest' pc') :
    hasBytesAt code pc expected ∧
    CursorMatches code cur' rest' pc' ∧
    pc' = pc + expected.length ∧
    pc' < 2 ^ 31 := by
  unfold consumeBytesAt at h
  cases hc : consumeBytes expected cur rest with
  | err => rw [hc] at h; cases h
  | ok c1 r1 =>
    rw [hc] at h; dsimp only at h; split at h
    · rename_i hlt
      injection h with hc1 hr1 hpc; subst hc1; subst hr1
      have hflat := ev_consumeBytes_sound expected cur c1 rest r1 hc
      have hdrop_eq : code.drop pc = expected ++ (c1 ++ r1.flatten) := by rw [hm.1, hflat]
      have hdrop' : code.drop (pc + expected.length) = c1 ++ r1.flatten := by
        have hd := congrArg (List.drop expected.length) hdrop_eq
        rw [List.drop_drop, List.drop_left] at hd; exact hd
      have hle' : pc + expected.length ≤ code.length := by
        have hlen := congrArg List.length hdrop_eq
        simp only [List.length_drop, List.length_append] at hlen
        have := hm.2; omega
      refine ⟨?_, ⟨by rw [← hpc]; exact hdrop', by omega⟩, hpc.symm, by omega⟩
      unfold hasBytesAt; rw [hdrop_eq, hdrop']
    · cases h

private theorem ev_consumePadBytes_sound (n : Nat) :
    ∀ (cur cur' : List UInt8) (rest rest' : List (List UInt8)),
      consumePadBytes n cur rest = .ok cur' rest' →
      ∃ pad : List UInt8, pad.length = n ∧ cur ++ rest.flatten = pad ++ (cur' ++ rest'.flatten) := by
  induction n with
  | zero =>
    intro cur cur' rest rest' h
    simp only [consumePadBytes, ScanRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    intro cur cur' rest rest' h
    cases cur with
    | cons b bs =>
      simp only [consumePadBytes] at h; split at h
      · rcases ih bs cur' rest rest' h with ⟨pad, hlen, hflat⟩
        exact ⟨b :: pad, by simp [hlen], by simpa [List.cons_append] using hflat⟩
      · cases h
    | nil =>
      simp only [consumePadBytes] at h
      cases hp : popFromRest rest with
      | none => rw [hp] at h; cases h
      | some b bs rs =>
        rw [hp] at h; dsimp only at h; split at h
        · rcases ih bs cur' rs rest' h with ⟨pad, hlen, hflat⟩
          have hf := ev_popFromRest_sound rest b bs rs hp
          exact ⟨b :: pad, by simp [hlen], by simpa [hf, List.cons_append] using hflat⟩
        · cases h

private theorem ev_cursorMatches_consumePadAt {code : List UInt8}
    {n : Nat} {cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat}
    (hm : CursorMatches code cur rest pc)
    (h : consumePadBytesAt n cur rest pc = .ok cur' rest' pc') :
    CursorMatches code cur' rest' pc' ∧ pc' = pc + n ∧ pc' < 2 ^ 31 := by
  unfold consumePadBytesAt at h
  cases hc : consumePadBytes n cur rest with
  | err => rw [hc] at h; cases h
  | ok c1 r1 =>
    rw [hc] at h; dsimp only at h; split at h
    · rename_i hlt
      injection h with hc1 hr1 hpc; subst hc1; subst hr1
      rcases ev_consumePadBytes_sound n cur c1 rest r1 hc with ⟨pad, hlen, hflat⟩
      have hdrop_eq : code.drop pc = pad ++ (c1 ++ r1.flatten) := by rw [hm.1, hflat]
      have hdrop' : code.drop (pc + n) = c1 ++ r1.flatten := by
        have hd := congrArg (List.drop pad.length) hdrop_eq
        rw [List.drop_drop, List.drop_left, hlen] at hd; exact hd
      have hle' : pc + n ≤ code.length := by
        have hl := congrArg List.length hdrop_eq
        simp only [List.length_drop, List.length_append, hlen] at hl
        have := hm.2; omega
      exact ⟨⟨by rw [← hpc]; exact hdrop', by omega⟩, hpc.symm, by omega⟩
    · cases h

private theorem ev_consumeBytesAt_cons_match (e : UInt8) (es : List UInt8)
    (b : UInt8) (bs : List UInt8) (rest : List (List UInt8)) (pc : Nat) :
    consumeBytesAt (e :: es) (b :: bs) rest pc =
    if b == e then consumeBytesAt es bs rest (pc + 1) else .err := by
  unfold consumeBytesAt; simp only [consumeBytes]
  cases heq : (b == e) with
  | false => simp
  | true =>
    simp only [↓reduceIte]
    cases consumeBytes es bs rest with
    | err => rfl
    | ok c1 r1 =>
      simp only [List.length_cons]
      rw [show pc + (es.length + 1) = (pc + 1) + es.length by omega]

private theorem ev_consumeBytesAt_cons_nil (e : UInt8) (es : List UInt8)
    (rest : List (List UInt8)) (pc : Nat) :
    consumeBytesAt (e :: es) [] rest pc =
    match popFromRest rest with
    | .none => .err
    | .some b bs rs => if b == e then consumeBytesAt es bs rs (pc + 1) else .err := by
  unfold consumeBytesAt; simp only [consumeBytes]
  cases popFromRest rest with
  | none => rfl
  | some b bs rs =>
    dsimp only
    cases (b == e) with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      cases consumeBytes es bs rs with
      | err => rfl
      | ok c1 r1 =>
        simp only [List.length_cons]
        rw [show pc + (es.length + 1) = (pc + 1) + es.length by omega]

private theorem ev_consumeBytesFastPc_eq_consumeBytesAt :
    ∀ (expected cur : List UInt8) (rest : List (List UInt8)) (pc : Nat),
      consumeBytesFastPc expected cur rest pc = consumeBytesAt expected cur rest pc
  | [], cur, rest, pc => by simp [consumeBytesFastPc, consumeBytesAt, consumeBytes]
  | [e0], cur, rest, pc => by
    unfold consumeBytesFastPc
    cases cur with
    | nil =>
      dsimp only; rw [ev_consumeBytesAt_cons_nil]; cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact ev_consumeBytesFastPc_eq_consumeBytesAt [] bs rs (pc + 1)
    | cons b bs =>
      dsimp only; rw [ev_consumeBytesAt_cons_match]; cases (b == e0) <;> first | rfl | exact ev_consumeBytesFastPc_eq_consumeBytesAt [] bs rest (pc + 1)
  | [e0, e1], cur, rest, pc => by
    unfold consumeBytesFastPc
    cases cur with
    | nil =>
      dsimp only; rw [ev_consumeBytesAt_cons_nil]; cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact ev_consumeBytesFastPc_eq_consumeBytesAt [e1] bs rs (pc + 1)
    | cons b bs =>
      dsimp only; rw [ev_consumeBytesAt_cons_match]; cases (b == e0) <;> first | rfl | exact ev_consumeBytesFastPc_eq_consumeBytesAt [e1] bs rest (pc + 1)
  | [e0, e1, e2], cur, rest, pc => by
    unfold consumeBytesFastPc
    cases cur with
    | nil =>
      dsimp only; rw [ev_consumeBytesAt_cons_nil]; cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact ev_consumeBytesFastPc_eq_consumeBytesAt [e1, e2] bs rs (pc + 1)
    | cons b bs =>
      dsimp only; rw [ev_consumeBytesAt_cons_match]; cases (b == e0) <;> first | rfl | exact ev_consumeBytesFastPc_eq_consumeBytesAt [e1, e2] bs rest (pc + 1)
  | e0 :: e1 :: e2 :: e3 :: es, cur, rest, pc => by
    unfold consumeBytesFastPc
    match cur with
    | [] =>
      dsimp only; rw [ev_consumeBytesAt_cons_nil]; cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact ev_consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) bs rs (pc + 1)
    | [b0] =>
      dsimp only; rw [ev_consumeBytesAt_cons_match]; cases (b0 == e0) <;> first | rfl | exact ev_consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) [] rest (pc + 1)
    | [b0, b1] =>
      dsimp only; rw [ev_consumeBytesAt_cons_match]; cases (b0 == e0) <;> first | rfl | exact ev_consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) [b1] rest (pc + 1)
    | [b0, b1, b2] =>
      dsimp only; rw [ev_consumeBytesAt_cons_match]; cases (b0 == e0) <;> first | rfl | exact ev_consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) [b1, b2] rest (pc + 1)
    | b0 :: b1 :: b2 :: b3 :: bs =>
      dsimp only
      rw [ev_consumeBytesAt_cons_match]; cases (b0 == e0); · rfl
      simp only [↓reduceIte]; rw [ev_consumeBytesAt_cons_match]; cases (b1 == e1); · rfl
      simp only [↓reduceIte]; rw [ev_consumeBytesAt_cons_match]; cases (b2 == e2); · rfl
      simp only [↓reduceIte]; rw [ev_consumeBytesAt_cons_match]; cases (b3 == e3); · rfl
      simp only [↓reduceIte]
      have h4 : pc + 4 = pc + 1 + 1 + 1 + 1 := by omega
      rw [h4]
      exact ev_consumeBytesFastPc_eq_consumeBytesAt es bs rest _

private theorem ev_validateCalleesStream_sound {linkedImage : List UInt8} :
    ∀ (cs : List LinkedCallee) (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat),
      CursorMatches linkedImage cur rest pc →
      validateCalleesStream cs cur rest pc = true →
      ∀ lc ∈ cs, hasBytesAt linkedImage lc.targetOff lc.calleeBytes
  | [], _, _, _, _, _ => fun _ hmem => by cases hmem
  | c :: cs, cur, rest, pc, hm, hval => by
    unfold validateCalleesStream at hval
    split at hval
    · rename_i hge
      cases hpad : consumePadBytesAt (c.targetOff - pc) cur rest pc with
      | err => rw [hpad] at hval; simp at hval
      | ok cur1 rest1 pc1 =>
        rw [hpad] at hval; dsimp only at hval
        rcases ev_cursorMatches_consumePadAt hm hpad with ⟨hm1, hpc1, _⟩
        have hpc1_eq : pc1 = c.targetOff := by omega
        subst hpc1_eq
        rw [ev_consumeBytesFastPc_eq_consumeBytesAt] at hval
        cases hcb : consumeBytesAt c.calleeBytes cur1 rest1 c.targetOff with
        | err => rw [hcb] at hval; simp at hval
        | ok cur2 rest2 pc2 =>
          rw [hcb] at hval; dsimp only at hval
          rcases ev_cursorMatches_consumeAt hm1 hcb with ⟨hbytes_c, hm2, _, _⟩
          intro lc hmem
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact hbytes_c
          · exact ev_validateCalleesStream_sound cs cur2 rest2 pc2 hm2 hval lc hrest
    · cases hval

private theorem ev_getLsbD_byte_ge (b : BitVec 8) (j : Nat) (hj : 8 ≤ j) :
    b.getLsbD j = false :=
  BitVec.getLsbD_of_ge b j hj

private theorem ev_shl_byte_getLsbD {w : Nat} (b : BitVec 8) (k i : Nat) (hk : k < 2 ^ w) (hi : i < w) :
    (BitVec.zeroExtend w b <<< BitVec.ofNat w k).getLsbD i =
    if k ≤ i ∧ i < k + 8 then b.getLsbD (i - k) else false := by
  simp only [HShiftLeft.hShiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  by_cases h : k ≤ i ∧ i < k + 8
  · have h1 : decide (i < k) = false := decide_eq_false (by omega)
    simp [h, hi, h1]
  · simp only [h, ↓reduceIte]
    by_cases hlt : i < k
    · simp [decide_eq_true hlt]
    · have hge : 8 ≤ i - k := by omega
      simp [hi, show ¬(i < k) by omega, ev_getLsbD_byte_ge b (i - k) hge]

private theorem ev_bv64_add_off_ne {rsp : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hne : a ≠ b) :
    rsp + BitVec.ofNat 64 a ≠ rsp + BitVec.ofNat 64 b := by
  intro heq
  have hsub := congrArg (· - rsp) heq
  rw [BitVec.add_comm rsp, BitVec.add_sub_cancel, BitVec.add_comm rsp, BitVec.add_sub_cancel] at hsub
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hne hnat

private theorem ev_writeU8Bv_read_ne (m : Mem) (p q : BitVec 64) (v : BitVec 8) (hne : p ≠ q) :
    writeU8Bv m p v q = m q := by
  unfold writeU8Bv writeU8
  simp [beq_false_of_ne (Ne.symm hne)]

private theorem ev_writeU64_read_byte_ne (m : Mem) (p q : BitVec 64) (v : BitVec 64)
    (h0 : p + 0#64 ≠ q) (h1 : p + 1#64 ≠ q) (h2 : p + 2#64 ≠ q) (h3 : p + 3#64 ≠ q)
    (h4 : p + 4#64 ≠ q) (h5 : p + 5#64 ≠ q) (h6 : p + 6#64 ≠ q) (h7 : p + 7#64 ≠ q) :
    writeU64 m p v q = m q := by
  unfold writeU64
  rw [ev_writeU8Bv_read_ne _ _ q _ h7, ev_writeU8Bv_read_ne _ _ q _ h6,
      ev_writeU8Bv_read_ne _ _ q _ h5, ev_writeU8Bv_read_ne _ _ q _ h4,
      ev_writeU8Bv_read_ne _ _ q _ h3, ev_writeU8Bv_read_ne _ _ q _ h2,
      ev_writeU8Bv_read_ne _ _ q _ h1, ev_writeU8Bv_read_ne _ _ q _ (by simpa using h0)]

private theorem ev_readU64_writeU64_slot_ne (m : Mem) (rsp : BitVec 64) (s1 s2 : Nat) (v : BitVec 64)
    (h1 : 8 * s1 + 8 < 2 ^ 32) (h2 : 8 * s2 + 8 < 2 ^ 32) (hne : s1 ≠ s2) :
    readU64 (writeU64 m (rsp + BitVec.ofNat 64 (8 * s1)) v) (rsp + BitVec.ofNat 64 (8 * s2)) =
      readU64 m (rsp + BitVec.ofNat 64 (8 * s2)) := by
  have hbyte : ∀ j : Nat, j < 8 →
      writeU64 m (rsp + BitVec.ofNat 64 (8 * s1)) v (rsp + BitVec.ofNat 64 (8 * s2) + BitVec.ofNat 64 j) =
      m (rsp + BitVec.ofNat 64 (8 * s2) + BitVec.ofNat 64 j) := by
    intro j hj
    have hne_k : ∀ k : Nat, k < 8 →
        rsp + BitVec.ofNat 64 (8 * s1) + BitVec.ofNat 64 k ≠
        rsp + BitVec.ofNat 64 (8 * s2) + BitVec.ofNat 64 j := by
      intro k hk
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact ev_bv64_add_off_ne (by omega) (by omega) (by omega)
    exact ev_writeU64_read_byte_ne m _ _ v
      (hne_k 0 (by omega)) (hne_k 1 (by omega)) (hne_k 2 (by omega)) (hne_k 3 (by omega))
      (hne_k 4 (by omega)) (hne_k 5 (by omega)) (hne_k 6 (by omega)) (hne_k 7 (by omega))
  unfold readU64
  have b0 := hbyte 0 (by omega); simp only [BitVec.add_zero] at b0
  rw [b0, hbyte 1 (by omega), hbyte 2 (by omega), hbyte 3 (by omega),
      hbyte 4 (by omega), hbyte 5 (by omega), hbyte 6 (by omega), hbyte 7 (by omega)]

private theorem ev_readU64_writeU64_same (m : Mem) (p v : BitVec 64) :
    readU64 (writeU64 m p v) p = v := by
  have hne : ∀ (a b : Nat), a < 8 → b < 8 → a ≠ b →
      ((p + BitVec.ofNat 64 a) == (p + BitVec.ofNat 64 b)) = false :=
    fun a b ha hb hab => beq_false_of_ne (ev_bv64_add_off_ne (by omega) (by omega) hab)
  have hne0 : ∀ (b : Nat), 0 < b → b < 8 → (p == (p + BitVec.ofNat 64 b)) = false := fun b h0 h8 => by
    simpa [BitVec.add_zero] using hne 0 b (by omega) h8 (by omega)
  have hb0 : (writeU64 m p v p).toBitVec = BitVec.extractLsb' 0 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne0 7 (by omega) (by omega), hne0 6 (by omega) (by omega), hne0 5 (by omega) (by omega),
      hne0 4 (by omega) (by omega), hne0 3 (by omega) (by omega), hne0 2 (by omega) (by omega),
      hne0 1 (by omega) (by omega), beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb1 : (writeU64 m p v (p + 1#64)).toBitVec = BitVec.extractLsb' 8 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 1 7 (by omega) (by omega) (by omega), hne 1 6 (by omega) (by omega) (by omega),
      hne 1 5 (by omega) (by omega) (by omega), hne 1 4 (by omega) (by omega) (by omega),
      hne 1 3 (by omega) (by omega) (by omega), hne 1 2 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb2 : (writeU64 m p v (p + 2#64)).toBitVec = BitVec.extractLsb' 16 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 2 7 (by omega) (by omega) (by omega), hne 2 6 (by omega) (by omega) (by omega),
      hne 2 5 (by omega) (by omega) (by omega), hne 2 4 (by omega) (by omega) (by omega),
      hne 2 3 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb3 : (writeU64 m p v (p + 3#64)).toBitVec = BitVec.extractLsb' 24 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 3 7 (by omega) (by omega) (by omega), hne 3 6 (by omega) (by omega) (by omega),
      hne 3 5 (by omega) (by omega) (by omega), hne 3 4 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb4 : (writeU64 m p v (p + 4#64)).toBitVec = BitVec.extractLsb' 32 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 4 7 (by omega) (by omega) (by omega), hne 4 6 (by omega) (by omega) (by omega),
      hne 4 5 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb5 : (writeU64 m p v (p + 5#64)).toBitVec = BitVec.extractLsb' 40 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 5 7 (by omega) (by omega) (by omega), hne 5 6 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb6 : (writeU64 m p v (p + 6#64)).toBitVec = BitVec.extractLsb' 48 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 6 7 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb7 : (writeU64 m p v (p + 7#64)).toBitVec = BitVec.extractLsb' 56 8 v := by
    simp only [writeU64, writeU8Bv, writeU8, beq_self_eq_true, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  unfold readU64
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_add]
  rw [ev_shl_byte_getLsbD (w := 64) _ 8 i (by omega) hi,
      ev_shl_byte_getLsbD (w := 64) _ 16 i (by omega) hi,
      ev_shl_byte_getLsbD (w := 64) _ 24 i (by omega) hi,
      ev_shl_byte_getLsbD (w := 64) _ 32 i (by omega) hi,
      ev_shl_byte_getLsbD (w := 64) _ 40 i (by omega) hi,
      ev_shl_byte_getLsbD (w := 64) _ 48 i (by omega) hi,
      ev_shl_byte_getLsbD (w := 64) _ 56 i (by omega) hi]
  by_cases h0 : i < 8
  · simp [h0, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
      show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp only [h0, decide_false, Bool.false_and, Bool.false_or]
    have hcases : (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
        (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
    rcases hcases with hc | hc | hc | hc | hc | hc | hc
    · simp [hc, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
        show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega,
        show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
        show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega,
        show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega,
        show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega,
        show i - 32 < 8 by omega, show 32 + (i - 32) = i by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega,
        show i - 40 < 8 by omega, show 40 + (i - 40) = i by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(56 ≤ i ∧ i < 64) by omega,
        show i - 48 < 8 by omega, show 48 + (i - 48) = i by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
        show i - 56 < 8 by omega, show 56 + (i - 56) = i by omega]

private theorem ev_checkSWStmtDefInit_mono :
    ∀ {stmt : StoreWorldStmt} {d0 d1 : List Nat},
      checkSWStmtDefInit d0 stmt = some d1 → ∀ s ∈ d0, s ∈ d1 := by
  intro stmt
  induction stmt with
  | nop =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit, Option.some.injEq] at h; subst h; exact hs
  | setConst _ _ =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit, Option.some.injEq] at h; subst h
    exact mem_addUniqueNat.mpr (Or.inr hs)
  | copy _ _ | binOp _ _ _ _ | load _ _ _ _ _ | loadBE _ _ _ _ _ | call _ _ _ _ | callSW _ _ _ _ =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact mem_addUniqueNat.mpr (Or.inr hs)
    · cases h
  | store _ _ _ _ _ | storeBE _ _ _ _ _ =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · injection h with heq; subst heq; exact hs
    · cases h
  | ifNz _ t e iht ihe =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · cases ht : checkSWStmtDefInit d0 t with
      | none => rw [ht] at h; cases h
      | some dT =>
        cases he : checkSWStmtDefInit d0 e with
        | none => rw [ht, he] at h; cases h
        | some dE =>
          rw [ht, he] at h; injection h with heq; subst heq
          exact mem_listInterNat.mpr ⟨iht ht s hs, ihe he s hs⟩
    · cases h
  | forLoop _ iterSlot body _ =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    split at h
    · cases hb : checkSWStmtDefInit (addUniqueNat iterSlot d0) body with
      | none => rw [hb] at h; cases h
      | some _ => rw [hb] at h; injection h with heq; subst heq; exact hs
    · cases h
  | pair s1 s2 ih1 ih2 =>
    intro d0 d1 h s hs; simp only [checkSWStmtDefInit] at h
    cases h1 : checkSWStmtDefInit d0 s1 with
    | none => rw [h1] at h; cases h
    | some dMid => rw [h1] at h; exact ih2 h s (ih1 h1 s hs)

private theorem ev_frameMatches_mono {numSlots : Nat} {d1 d2 : List Nat} {rsp : BitVec 64}
    {stackMem : Mem} {env : SlotEnv}
    (hsub : ∀ s ∈ d1, s ∈ d2)
    (hf : FrameMatches numSlots d2 rsp stackMem env) :
    FrameMatches numSlots d1 rsp stackMem env :=
  fun s hs hmem => hf s hs (hsub s hmem)

private theorem ev_frameMatches_update {numSlots : Nat} {defInit : List Nat} {rsp : BitVec 64}
    {stackMem : Mem} {env : SlotEnv} {dst : Nat} {v : BitVec 64}
    (hf : FrameMatches numSlots defInit rsp stackMem env)
    (hdst : dst < numSlots) (hbound : 8 * numSlots < 2 ^ 32) :
    FrameMatches numSlots (addUniqueNat dst defInit) rsp
      (writeU64 stackMem (rsp + BitVec.ofNat 64 (8 * dst)) v) (updateSlot env dst v) := by
  intro s hs hmem
  by_cases heq : s = dst
  · subst heq; simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
    exact ev_readU64_writeU64_same stackMem _ v
  · simp only [updateSlot, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
    rw [ev_readU64_writeU64_slot_ne stackMem rsp dst s v (by omega) (by omega) (Ne.symm heq)]
    have hmem0 : s ∈ defInit := by
      rcases mem_addUniqueNat.mp hmem with rfl | h0
      · exact absurd rfl heq
      · exact h0
    exact hf s hs hmem0

-- Kernel-reducible `rfl` decode helpers (do not reference private `decodeSW_*` names)
private theorem ev_decode_loadSlot_raw (b0 b1 b2 b3 : UInt8) (tail : List UInt8) :
    decodeStoreWorldBytes (0x48 :: 0x8b :: 0x84 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.loadSlot .rax (leBytesToU32 b0 b1 b2 b3).toNat), 8) ∧
    decodeStoreWorldBytes (0x48 :: 0x8b :: 0x8c :: 0x24 :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.loadSlot .rcx (leBytesToU32 b0 b1 b2 b3).toNat), 8) ∧
    decodeStoreWorldBytes (0x48 :: 0x8b :: 0x94 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.loadSlot .rdx (leBytesToU32 b0 b1 b2 b3).toNat), 8) ∧
    decodeStoreWorldBytes (0x48 :: 0x8b :: 0xb4 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.loadSlot .rsi (leBytesToU32 b0 b1 b2 b3).toNat), 8) ∧
    decodeStoreWorldBytes (0x48 :: 0x8b :: 0xbc :: 0x24 :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.loadSlot .rdi (leBytesToU32 b0 b1 b2 b3).toNat), 8) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem ev_decode_storeSlot_raw (b0 b1 b2 b3 : UInt8) (tail : List UInt8) :
    decodeStoreWorldBytes (0x48 :: 0x89 :: 0x84 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.storeSlot .rax (leBytesToU32 b0 b1 b2 b3).toNat), 8) ∧
    decodeStoreWorldBytes (0x48 :: 0x89 :: 0x8c :: 0x24 :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.storeSlot .rcx (leBytesToU32 b0 b1 b2 b3).toNat), 8) ∧
    decodeStoreWorldBytes (0x48 :: 0x89 :: 0x94 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.storeSlot .rdx (leBytesToU32 b0 b1 b2 b3).toNat), 8) ∧
    decodeStoreWorldBytes (0x48 :: 0x89 :: 0xb4 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.storeSlot .rsi (leBytesToU32 b0 b1 b2 b3).toNat), 8) ∧
    decodeStoreWorldBytes (0x48 :: 0x89 :: 0xbc :: 0x24 :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.storeSlot .rdi (leBytesToU32 b0 b1 b2 b3).toNat), 8) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem ev_decode_loadSlot {code : List UInt8} {pc : Nat} {r : SlotReg} {s : Nat}
    (hb : hasBytesAt code pc (loadSlotBytes r s)) (hs : 8 * s < 2 ^ 32) :
    decodeStoreWorldAt code pc = some (.base (.loadSlot r (8 * s)), 8) := by
  unfold decodeStoreWorldAt; rw [hb]
  have hle := leBytesToU32_u32le (8 * s) hs
  have hmod : (BitVec.ofNat 32 (8 * s)).toNat = 8 * s := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  cases r <;> (
    simp only [loadSlotBytes, u32le, List.cons_append, List.nil_append]
    first
    | rw [(ev_decode_loadSlot_raw ..).1, hle, hmod]
    | rw [(ev_decode_loadSlot_raw ..).2.1, hle, hmod]
    | rw [(ev_decode_loadSlot_raw ..).2.2.1, hle, hmod]
    | rw [(ev_decode_loadSlot_raw ..).2.2.2.1, hle, hmod]
    | rw [(ev_decode_loadSlot_raw ..).2.2.2.2, hle, hmod])

private theorem ev_decode_storeSlot {code : List UInt8} {pc : Nat} {r : SlotReg} {s : Nat}
    (hb : hasBytesAt code pc (storeSlotBytes r s)) (hs : 8 * s < 2 ^ 32) :
    decodeStoreWorldAt code pc = some (.base (.storeSlot r (8 * s)), 8) := by
  unfold decodeStoreWorldAt; rw [hb]
  have hle := leBytesToU32_u32le (8 * s) hs
  have hmod : (BitVec.ofNat 32 (8 * s)).toNat = 8 * s := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  cases r <;> (
    simp only [storeSlotBytes, u32le, List.cons_append, List.nil_append]
    first
    | rw [(ev_decode_storeSlot_raw ..).1, hle, hmod]
    | rw [(ev_decode_storeSlot_raw ..).2.1, hle, hmod]
    | rw [(ev_decode_storeSlot_raw ..).2.2.1, hle, hmod]
    | rw [(ev_decode_storeSlot_raw ..).2.2.2.1, hle, hmod]
    | rw [(ev_decode_storeSlot_raw ..).2.2.2.2, hle, hmod])

private theorem ev_decode_movabs_raw (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (tail : List UInt8) :
    decodeStoreWorldBytes (0x48 :: 0xb8 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: tail) =
      some (.base (.movabsRax (leBytesToU64 b0 b1 b2 b3 b4 b5 b6 b7)), 10) := rfl

private theorem ev_decode_subRsp_raw (b0 b1 b2 b3 : UInt8) (tail : List UInt8) :
    decodeStoreWorldBytes (0x48 :: 0x81 :: 0xec :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.subRspImm32 (leBytesToU32 b0 b1 b2 b3).toNat), 7) := rfl

private theorem ev_decode_addRsp_raw (b0 b1 b2 b3 : UInt8) (tail : List UInt8) :
    decodeStoreWorldBytes (0x48 :: 0x81 :: 0xc4 :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.addRspImm32 (leBytesToU32 b0 b1 b2 b3).toNat), 7) := rfl

private theorem ev_decode_je_raw (b0 b1 b2 b3 : UInt8) (tail : List UInt8) :
    decodeStoreWorldBytes (0x0f :: 0x84 :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.jeRel32 (leBytesToU32 b0 b1 b2 b3)), 6) := rfl

private theorem ev_decode_jae_raw (b0 b1 b2 b3 : UInt8) (tail : List UInt8) :
    decodeStoreWorldBytes (0x0f :: 0x83 :: b0 :: b1 :: b2 :: b3 :: tail) =
      some (.base (.jaeRel32 (leBytesToU32 b0 b1 b2 b3)), 6) := rfl

private theorem ev_ofInt32_toInt (x : Int) (hlo : -(2 ^ 31 : Int) ≤ x) (hhi : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).toInt = x := by
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  have h := leBytesToU32_i32le_toInt x hlo hhi
  dsimp only at h; rw [hle, hbv] at h; exact h

private theorem ev_decode_callRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0xe8] ++ i32le x)) :
    decodeStoreWorldAt code pc = some (.base (.callRel32 (BitVec.ofInt 32 x)), 5) := by
  unfold decodeStoreWorldAt; rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeStoreWorldBytes, hle, hbv]

private theorem ev_decode_jmpRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0xe9] ++ i32le x)) :
    decodeStoreWorldAt code pc = some (.base (.jmpRel32 (BitVec.ofInt 32 x)), 5) := by
  unfold decodeStoreWorldAt; rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeStoreWorldBytes, hle, hbv]

private theorem ev_decode_jeRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0x0f, 0x84] ++ i32le x)) :
    decodeStoreWorldAt code pc = some (.base (.jeRel32 (BitVec.ofInt 32 x)), 6) := by
  unfold decodeStoreWorldAt; rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append]
  rw [ev_decode_je_raw, hle, hbv]

private theorem ev_decode_jaeRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0x0f, 0x83] ++ i32le x)) :
    decodeStoreWorldAt code pc = some (.base (.jaeRel32 (BitVec.ofInt 32 x)), 6) := by
  unfold decodeStoreWorldAt; rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append]
  rw [ev_decode_jae_raw, hle, hbv]

private theorem ev_cmpFlags64_zf (a b : BitVec 64) : (cmpFlags64 a b).zf = (a == b) := by
  simp only [cmpFlags64]
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#64 := fun hz => h (by
      have h1 := congrArg (· + b) hz; rwa [BitVec.sub_add_cancel, BitVec.zero_add] at h1)
    simp [beq_false_of_ne h, beq_false_of_ne hne]

private theorem ev_cmpFlags64_ule (a b : BitVec 64) :
    ((cmpFlags64 a b).cf || (cmpFlags64 a b).zf) = BitVec.ule a b := by
  rw [ev_cmpFlags64_zf]
  simp only [cmpFlags64, BitVec.ult, BitVec.ule]
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, Bool.or_false]
    have hneq : a.toNat ≠ b.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
    by_cases hlt : a.toNat < b.toNat <;> simp [hlt, show (a.toNat ≤ b.toNat ↔ a.toNat < b.toNat) by omega]

private theorem ev_cmpFlags64_sf_xor_of (a b : BitVec 64) :
    ((cmpFlags64 a b).sf != (cmpFlags64 a b).of) = BitVec.slt a b := by
  simp only [cmpFlags64, BitVec.slt]
  have ha_lt := a.isLt; have hb_lt := b.isLt
  have hsub : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  have hmsb : ∀ x : BitVec 64, x.msb = true ↔ 2 ^ 63 ≤ x.toNat := fun x => by rw [BitVec.msb_eq_decide]; simp
  have hti : ∀ x : BitVec 64, x.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 :=
    fun x => by rw [BitVec.toInt]; split <;> split <;> omega
  have ha_iff := hmsb a; have hb_iff := hmsb b; have hd_iff := hmsb (a - b)
  rw [hti a, hti b]
  cases ha : a.msb <;> cases hb : b.msb <;> cases hd : (a - b).msb <;>
    simp only [ha, hb, hd, Bool.bne_false, Bool.bne_true, Bool.false_and, Bool.true_and,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, true_iff, false_iff] at ha_iff hb_iff hd_iff ⊢
  all_goals first
    | (symm; rw [decide_eq_true_eq]; split <;> split <;> omega)
    | (symm; rw [decide_eq_false_iff_not]; split <;> split <;> omega)
    | omega

private theorem ev_cmpFlags64_sle (a b : BitVec 64) :
    ((cmpFlags64 a b).zf || ((cmpFlags64 a b).sf != (cmpFlags64 a b).of)) = BitVec.sle a b := by
  rw [ev_cmpFlags64_zf, ev_cmpFlags64_sf_xor_of]
  simp only [BitVec.sle, BitVec.slt]
  by_cases h : a = b
  · subst h; simp
  · rw [beq_false_of_ne h, Bool.false_or]
    have hneq : a.toInt ≠ b.toInt := fun heq => h (BitVec.eq_of_toInt_eq heq)
    by_cases hlt : a.toInt < b.toInt <;> simp [hlt, show (a.toInt ≤ b.toInt ↔ a.toInt < b.toInt) by omega]

private theorem ev_setcc_movzx_val (old : BitVec 64) (b : Bool) :
    (((old &&& 0xFFFFFFFFFFFFFF00#64) ||| (if b then 1#64 else 0#64)) &&& 0xFF#64) =
    if b then 1#64 else 0#64 := by
  cases b <;> (
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    by_cases h8 : i < 8
    · have hm1 : (0xFFFFFFFFFFFFFF00#64 : BitVec 64).getLsbD i = false := by
        match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
      have hm2 : (0xFF#64 : BitVec 64).getLsbD i = true := by
        match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
      simp [hm1, hm2]
    · have hm2 : (0xFF#64 : BitVec 64).getLsbD i = false := by
        have : (0xFF#64 : BitVec 64) = BitVec.zeroExtend 64 (0xFF#8) := rfl
        rw [this, BitVec.getLsbD_setWidth]; simp [ev_getLsbD_byte_ge _ i (by omega)]
      have h1 : (1#64 : BitVec 64).getLsbD i = false := by
        have : (1#64 : BitVec 64) = BitVec.zeroExtend 64 (1#8) := rfl
        rw [this, BitVec.getLsbD_setWidth]; simp [ev_getLsbD_byte_ge _ i (by omega)]
      simp [hm2, h1])

private theorem ev_step_nonMem {cfg : ProtectedEventConfig} {code : List UInt8}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc} {s0 s1 : CallLinkState}
    (h : StepStoreWorldNonCall code s0 s1)
    (hno : nonCallStepEvents cfg code s0 = []) :
    StepStoreWorldLinkedWithEvents cfg code callees havoc 1 [] s0 s1 := by
  simpa [hno] using StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) h

private theorem ev_step_nil {cfg : ProtectedEventConfig} {code : List UInt8}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {n t : Nat} {ev : List ProtectedEvent} {s0 s1 s2 : CallLinkState}
    (h1 : StepStoreWorldLinkedWithEvents cfg code callees havoc 1 [] s0 s1)
    (h2 : ExecStoreWorldLinkedWithEvents cfg code callees havoc n t ev s1 s2) :
    ExecStoreWorldLinkedWithEvents cfg code callees havoc (n + 1) (1 + t) ev s0 s2 :=
  .step h1 h2

private theorem ev_trans_nil_left {cfg : ProtectedEventConfig} {code : List UInt8}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {n1 t1 n2 t2 : Nat} {ev : List ProtectedEvent} {s0 s1 s2 : CallLinkState}
    (h1 : ExecStoreWorldLinkedWithEvents cfg code callees havoc n1 t1 [] s0 s1)
    (h2 : ExecStoreWorldLinkedWithEvents cfg code callees havoc n2 t2 ev s1 s2) :
    ExecStoreWorldLinkedWithEvents cfg code callees havoc (n1 + n2) (t1 + t2) ev s0 s2 :=
  execStoreWorldLinkedWithEvents_trans h1 h2

private theorem ev_trans_nil_right {cfg : ProtectedEventConfig} {code : List UInt8}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {n1 t1 n2 t2 : Nat} {ev : List ProtectedEvent} {s0 s1 s2 : CallLinkState}
    (h1 : ExecStoreWorldLinkedWithEvents cfg code callees havoc n1 t1 ev s0 s1)
    (h2 : ExecStoreWorldLinkedWithEvents cfg code callees havoc n2 t2 [] s1 s2) :
    ExecStoreWorldLinkedWithEvents cfg code callees havoc (n1 + n2) (t1 + t2) ev s0 s2 := by
  have h := execStoreWorldLinkedWithEvents_trans h1 h2
  rwa [List.append_nil] at h

private theorem ev_exec_binOpCore {cfg : ProtectedEventConfig} {code : List UInt8}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {st : CallLinkState} {op : ScalarBinOp}
    (hrun : st.halted = false)
    (hb : hasBytesAt code st.pc (binOpCoreBytes op)) :
    ∃ flags',
      ExecStoreWorldLinkedWithEvents cfg code callees havoc (binOpCoreSteps op) (binOpCoreSteps op) [] st
        { st with rax := evalScalarBinOp op st.rax st.rcx,
                  flags := flags',
                  pc := st.pc + (binOpCoreBytes op).length } := by
  cases op with
  | add =>
    have hd : decodeStoreWorldAt code st.pc = some (.base .addRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    exact ⟨st.flags, execStoreWorldLinkedWithEvents_single (ev_step_nonMem (.addRaxRcx hrun hd) (by simp only [nonCallStepEvents, hd]))⟩
  | sub =>
    have hd : decodeStoreWorldAt code st.pc = some (.base .subRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    exact ⟨st.flags, execStoreWorldLinkedWithEvents_single (ev_step_nonMem (.subRaxRcx hrun hd) (by simp only [nonCallStepEvents, hd]))⟩
  | mul =>
    have hd : decodeStoreWorldAt code st.pc = some (.base .imulRaxRcx, 4) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    exact ⟨st.flags, execStoreWorldLinkedWithEvents_single (ev_step_nonMem (.imulRaxRcx hrun hd) (by simp only [nonCallStepEvents, hd]))⟩
  | band =>
    have hd : decodeStoreWorldAt code st.pc = some (.base .andRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    exact ⟨st.flags, execStoreWorldLinkedWithEvents_single (ev_step_nonMem (.andRaxRcx hrun hd) (by simp only [nonCallStepEvents, hd]))⟩
  | bor =>
    have hd : decodeStoreWorldAt code st.pc = some (.base .orRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    exact ⟨st.flags, execStoreWorldLinkedWithEvents_single (ev_step_nonMem (.orRaxRcx hrun hd) (by simp only [nonCallStepEvents, hd]))⟩
  | bxor =>
    have hd : decodeStoreWorldAt code st.pc = some (.base .xorRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    exact ⟨st.flags, execStoreWorldLinkedWithEvents_single (ev_step_nonMem (.xorRaxRcx hrun hd) (by simp only [nonCallStepEvents, hd]))⟩
  | shl =>
    have hd : decodeStoreWorldAt code st.pc = some (.base .shlRaxCl, 3) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    exact ⟨st.flags, execStoreWorldLinkedWithEvents_single (ev_step_nonMem (.shlRaxCl hrun hd) (by simp only [nonCallStepEvents, hd]))⟩
  | shr =>
    have hd : decodeStoreWorldAt code st.pc = some (.base .shrRaxCl, 3) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    exact ⟨st.flags, execStoreWorldLinkedWithEvents_single (ev_step_nonMem (.shrRaxCl hrun hd) (by simp only [nonCallStepEvents, hd]))⟩
  | eq =>
    have ⟨h1, h23⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x94, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) from hb)
    have ⟨h2, h3⟩ := hasBytesAt_append.mp h23
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0x94, 0xc0] := by simpa using h2
    have h3' : hasBytesAt code (st.pc + 3 + 3) [0x48, 0x0f, 0xb6, 0xc0] := by simpa using h3
    have d1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .seteAl, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have d3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by unfold decodeStoreWorldAt; rw [h3']; rfl
    have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.cmpRaxRcx hrun d1) (by simp only [nonCallStepEvents, d1])
    have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.seteAl (st := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }) hrun d2) (by simp only [nonCallStepEvents, d2])
    have s3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.movzxRaxAl (st := { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if (cmpFlags64 st.rax st.rcx).zf then 1#64 else 0#64), flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 + 3 }) hrun d3) (by simp only [nonCallStepEvents, d3])
    have hx := ev_step_nil s1 (ev_step_nil s2 (execStoreWorldLinkedWithEvents_single s3))
    rw [ev_cmpFlags64_zf, ev_setcc_movzx_val, show st.pc + 3 + 3 + 4 = st.pc + (binOpCoreBytes .eq).length by rfl] at hx
    exact ⟨cmpFlags64 st.rax st.rcx, hx⟩
  | ne =>
    have ⟨h1, h23⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x95, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) from hb)
    have ⟨h2, h3⟩ := hasBytesAt_append.mp h23
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0x95, 0xc0] := by simpa using h2
    have h3' : hasBytesAt code (st.pc + 3 + 3) [0x48, 0x0f, 0xb6, 0xc0] := by simpa using h3
    have d1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .setneAl, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have d3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by unfold decodeStoreWorldAt; rw [h3']; rfl
    have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.cmpRaxRcx hrun d1) (by simp only [nonCallStepEvents, d1])
    have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.setneAl (st := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }) hrun d2) (by simp only [nonCallStepEvents, d2])
    have s3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.movzxRaxAl (st := { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if !(cmpFlags64 st.rax st.rcx).zf then 1#64 else 0#64), flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 + 3 }) hrun d3) (by simp only [nonCallStepEvents, d3])
    have hx := ev_step_nil s1 (ev_step_nil s2 (execStoreWorldLinkedWithEvents_single s3))
    rw [ev_cmpFlags64_zf, ev_setcc_movzx_val, show st.pc + 3 + 3 + 4 = st.pc + (binOpCoreBytes .ne).length by rfl] at hx
    exact ⟨cmpFlags64 st.rax st.rcx, hx⟩
  | ult =>
    have ⟨h1, h23⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x92, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) from hb)
    have ⟨h2, h3⟩ := hasBytesAt_append.mp h23
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0x92, 0xc0] := by simpa using h2
    have h3' : hasBytesAt code (st.pc + 3 + 3) [0x48, 0x0f, 0xb6, 0xc0] := by simpa using h3
    have d1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .setbAl, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have d3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by unfold decodeStoreWorldAt; rw [h3']; rfl
    have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.cmpRaxRcx hrun d1) (by simp only [nonCallStepEvents, d1])
    have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.setbAl (st := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }) hrun d2) (by simp only [nonCallStepEvents, d2])
    have s3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.movzxRaxAl (st := { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if (cmpFlags64 st.rax st.rcx).cf then 1#64 else 0#64), flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 + 3 }) hrun d3) (by simp only [nonCallStepEvents, d3])
    have hx := ev_step_nil s1 (ev_step_nil s2 (execStoreWorldLinkedWithEvents_single s3))
    have hcf : (cmpFlags64 st.rax st.rcx).cf = BitVec.ult st.rax st.rcx := rfl
    rw [hcf, ev_setcc_movzx_val, show st.pc + 3 + 3 + 4 = st.pc + (binOpCoreBytes .ult).length by rfl] at hx
    exact ⟨cmpFlags64 st.rax st.rcx, hx⟩
  | ule =>
    have ⟨h1, h23⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x96, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) from hb)
    have ⟨h2, h3⟩ := hasBytesAt_append.mp h23
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0x96, 0xc0] := by simpa using h2
    have h3' : hasBytesAt code (st.pc + 3 + 3) [0x48, 0x0f, 0xb6, 0xc0] := by simpa using h3
    have d1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .setbeAl, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have d3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by unfold decodeStoreWorldAt; rw [h3']; rfl
    have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.cmpRaxRcx hrun d1) (by simp only [nonCallStepEvents, d1])
    have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.setbeAl (st := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }) hrun d2) (by simp only [nonCallStepEvents, d2])
    have s3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.movzxRaxAl (st := { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if (cmpFlags64 st.rax st.rcx).cf || (cmpFlags64 st.rax st.rcx).zf then 1#64 else 0#64), flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 + 3 }) hrun d3) (by simp only [nonCallStepEvents, d3])
    have hx := ev_step_nil s1 (ev_step_nil s2 (execStoreWorldLinkedWithEvents_single s3))
    rw [ev_cmpFlags64_ule, ev_setcc_movzx_val, show st.pc + 3 + 3 + 4 = st.pc + (binOpCoreBytes .ule).length by rfl] at hx
    exact ⟨cmpFlags64 st.rax st.rcx, hx⟩
  | slt =>
    have ⟨h1, h23⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x9c, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) from hb)
    have ⟨h2, h3⟩ := hasBytesAt_append.mp h23
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0x9c, 0xc0] := by simpa using h2
    have h3' : hasBytesAt code (st.pc + 3 + 3) [0x48, 0x0f, 0xb6, 0xc0] := by simpa using h3
    have d1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .setlAl, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have d3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by unfold decodeStoreWorldAt; rw [h3']; rfl
    have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.cmpRaxRcx hrun d1) (by simp only [nonCallStepEvents, d1])
    have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.setlAl (st := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }) hrun d2) (by simp only [nonCallStepEvents, d2])
    have s3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.movzxRaxAl (st := { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if (cmpFlags64 st.rax st.rcx).sf != (cmpFlags64 st.rax st.rcx).of then 1#64 else 0#64), flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 + 3 }) hrun d3) (by simp only [nonCallStepEvents, d3])
    have hx := ev_step_nil s1 (ev_step_nil s2 (execStoreWorldLinkedWithEvents_single s3))
    rw [ev_cmpFlags64_sf_xor_of, ev_setcc_movzx_val, show st.pc + 3 + 3 + 4 = st.pc + (binOpCoreBytes .slt).length by rfl] at hx
    exact ⟨cmpFlags64 st.rax st.rcx, hx⟩
  | sle =>
    have ⟨h1, h23⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x9e, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) from hb)
    have ⟨h2, h3⟩ := hasBytesAt_append.mp h23
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0x9e, 0xc0] := by simpa using h2
    have h3' : hasBytesAt code (st.pc + 3 + 3) [0x48, 0x0f, 0xb6, 0xc0] := by simpa using h3
    have d1 : decodeStoreWorldAt code st.pc = some (.base .cmpRaxRcx, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.base .setleAl, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have d3 : decodeStoreWorldAt code (st.pc + 3 + 3) = some (.base .movzxRaxAl, 4) := by unfold decodeStoreWorldAt; rw [h3']; rfl
    have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.cmpRaxRcx hrun d1) (by simp only [nonCallStepEvents, d1])
    have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.setleAl (st := { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }) hrun d2) (by simp only [nonCallStepEvents, d2])
    have s3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.movzxRaxAl (st := { st with rax := (st.rax &&& 0xFFFFFFFFFFFFFF00#64) ||| (if (cmpFlags64 st.rax st.rcx).zf || ((cmpFlags64 st.rax st.rcx).sf != (cmpFlags64 st.rax st.rcx).of) then 1#64 else 0#64), flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 + 3 }) hrun d3) (by simp only [nonCallStepEvents, d3])
    have hx := ev_step_nil s1 (ev_step_nil s2 (execStoreWorldLinkedWithEvents_single s3))
    rw [ev_cmpFlags64_sle, ev_setcc_movzx_val, show st.pc + 3 + 3 + 4 = st.pc + (binOpCoreBytes .sle).length by rfl] at hx
    exact ⟨cmpFlags64 st.rax st.rcx, hx⟩

private theorem ev_exec_loadCore {cfg : ProtectedEventConfig} {code : List UInt8}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {st : CallLinkState} {lw : LoadWidth}
    (hrun : st.halted = false)
    (hb : hasBytesAt code st.pc (loadCoreBytes lw))
    (hauth : inAnyRangeSpanB (st.rdi + st.rcx) lw.byteWidth st.readable = true) :
    ExecStoreWorldLinkedWithEvents cfg code callees havoc 1 1
      (protectedReadEvents cfg.protectedRegions (st.rdi + st.rcx) lw.byteWidth) st
      { st with rax := readLoadWidth st.mem (st.rdi + st.rcx) lw,
                pc := st.pc + (loadCoreBytes lw).length } := by
  cases lw with
  | u8 =>
    have hd : decodeStoreWorldAt code st.pc = some (.base (.loadMem .u8), 5) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    have hstep := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) (.loadMem hrun hd hauth)
    simp only [nonCallStepEvents, hd] at hstep
    exact execStoreWorldLinkedWithEvents_single hstep
  | u16 =>
    have hd : decodeStoreWorldAt code st.pc = some (.base (.loadMem .u16), 5) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    have hstep := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) (.loadMem hrun hd hauth)
    simp only [nonCallStepEvents, hd] at hstep
    exact execStoreWorldLinkedWithEvents_single hstep
  | u32 =>
    have hd : decodeStoreWorldAt code st.pc = some (.base (.loadMem .u32), 3) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    have hstep := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) (.loadMem hrun hd hauth)
    simp only [nonCallStepEvents, hd] at hstep
    exact execStoreWorldLinkedWithEvents_single hstep
  | u64 =>
    have hd : decodeStoreWorldAt code st.pc = some (.base (.loadMem .u64), 4) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    have hstep := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) (.loadMem hrun hd hauth)
    simp only [nonCallStepEvents, hd] at hstep
    exact execStoreWorldLinkedWithEvents_single hstep

private theorem ev_exec_loadBECore {cfg : ProtectedEventConfig} {code : List UInt8}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {st : CallLinkState} {lw : LoadWidth}
    (hrun : st.halted = false)
    (hb : hasBytesAt code st.pc (loadBECoreBytes lw))
    (hauth : inAnyRangeSpanB (st.rdi + st.rcx) lw.byteWidth st.readable = true) :
    ExecStoreWorldLinkedWithEvents cfg code callees havoc (loadBESteps lw - 3) (loadBESteps lw - 3)
      (protectedReadEvents cfg.protectedRegions (st.rdi + st.rcx) lw.byteWidth) st
      { st with rax := readLoadWidthBE st.mem (st.rdi + st.rcx) lw,
                pc := st.pc + (loadBECoreBytes lw).length } := by
  cases lw with
  | u8 =>
    have hd : decodeStoreWorldAt code st.pc = some (.base (.loadMem .u8), 5) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    have hstep := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) (.loadMem hrun hd hauth)
    simp only [nonCallStepEvents, hd] at hstep
    exact execStoreWorldLinkedWithEvents_single hstep
  | u16 =>
    have ⟨h1, h2⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x0f, 0xb7, 0x04, 0x0f] ++ [0x86, 0xe0]) from hb)
    have h2' : hasBytesAt code (st.pc + 5) [0x86, 0xe0] := by simpa using h2
    have d1 : decodeStoreWorldAt code st.pc = some (.base (.loadMem .u16), 5) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 5) = some (.bswap16Ax, 2) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have s1 := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) (.loadMem hrun d1 hauth)
    simp only [nonCallStepEvents, d1] at s1
    have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
      (.bswap16Ax (st := { st with rax := readLoadWidth st.mem (st.rdi + st.rcx) .u16, pc := st.pc + 5 }) hrun d2)
      (by simp only [nonCallStepEvents, d2])
    have hx := ev_trans_nil_right (execStoreWorldLinkedWithEvents_single s1) (execStoreWorldLinkedWithEvents_single s2)
    rw [show readLoadWidth st.mem (st.rdi + st.rcx) .u16 = BitVec.zeroExtend 64 (readU16 st.mem (st.rdi + st.rcx)) from rfl,
        bswap16_readU16, show st.pc + 5 + 2 = st.pc + (loadBECoreBytes .u16).length by rfl] at hx
    exact hx
  | u32 =>
    have ⟨h1, h2⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x8b, 0x04, 0x0f] ++ [0x0f, 0xc8]) from hb)
    have h2' : hasBytesAt code (st.pc + 3) [0x0f, 0xc8] := by simpa using h2
    have d1 : decodeStoreWorldAt code st.pc = some (.base (.loadMem .u32), 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.bswap32Eax, 2) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have s1 := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) (.loadMem hrun d1 hauth)
    simp only [nonCallStepEvents, d1] at s1
    have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
      (.bswap32Eax (st := { st with rax := readLoadWidth st.mem (st.rdi + st.rcx) .u32, pc := st.pc + 3 }) hrun d2)
      (by simp only [nonCallStepEvents, d2])
    have hx := ev_trans_nil_right (execStoreWorldLinkedWithEvents_single s1) (execStoreWorldLinkedWithEvents_single s2)
    rw [show readLoadWidth st.mem (st.rdi + st.rcx) .u32 = BitVec.zeroExtend 64 (readU32 st.mem (st.rdi + st.rcx)) from rfl,
        bswap32_readU32, show st.pc + 3 + 2 = st.pc + (loadBECoreBytes .u32).length by rfl] at hx
    exact hx
  | u64 =>
    have ⟨h1, h2⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x8b, 0x04, 0x0f] ++ [0x48, 0x0f, 0xc8]) from hb)
    have h2' : hasBytesAt code (st.pc + 4) [0x48, 0x0f, 0xc8] := by simpa using h2
    have d1 : decodeStoreWorldAt code st.pc = some (.base (.loadMem .u64), 4) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 4) = some (.bswap64Rax, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have s1 := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) (.loadMem hrun d1 hauth)
    simp only [nonCallStepEvents, d1] at s1
    have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
      (.bswap64Rax (st := { st with rax := readLoadWidth st.mem (st.rdi + st.rcx) .u64, pc := st.pc + 4 }) hrun d2)
      (by simp only [nonCallStepEvents, d2])
    have hx := ev_trans_nil_right (execStoreWorldLinkedWithEvents_single s1) (execStoreWorldLinkedWithEvents_single s2)
    rw [show readLoadWidth st.mem (st.rdi + st.rcx) .u64 = readU64 st.mem (st.rdi + st.rcx) from rfl,
        bswap64_readU64, show st.pc + 4 + 3 = st.pc + (loadBECoreBytes .u64).length by rfl] at hx
    exact hx

private theorem ev_exec_storeCore {cfg : ProtectedEventConfig} {code : List UInt8}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {st : CallLinkState} {sw : StoreWidth}
    (hrun : st.halted = false)
    (hb : hasBytesAt code st.pc (storeCoreBytes sw))
    (hauth : inAnyRangeSpanB (st.rdi + st.rcx) sw.byteWidth st.writable = true) :
    ExecStoreWorldLinkedWithEvents cfg code callees havoc 1 1
      (protectedWriteEvents cfg.protectedRegions (st.rdi + st.rcx) sw.byteWidth st.rax) st
      { st with mem := writeStoreWidth st.mem (st.rdi + st.rcx) sw st.rax,
                pc := st.pc + (storeCoreBytes sw).length } := by
  cases sw with
  | u8 =>
    have hd : decodeStoreWorldAt code st.pc = some (.storeMem .u8, 3) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    have hstep := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) (.storeMem hrun hd hauth)
    simp only [nonCallStepEvents, hd] at hstep
    exact execStoreWorldLinkedWithEvents_single hstep
  | u16 =>
    have hd : decodeStoreWorldAt code st.pc = some (.storeMem .u16, 4) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    have hstep := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) (.storeMem hrun hd hauth)
    simp only [nonCallStepEvents, hd] at hstep
    exact execStoreWorldLinkedWithEvents_single hstep
  | u32 =>
    have hd : decodeStoreWorldAt code st.pc = some (.storeMem .u32, 3) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    have hstep := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) (.storeMem hrun hd hauth)
    simp only [nonCallStepEvents, hd] at hstep
    exact execStoreWorldLinkedWithEvents_single hstep
  | u64 =>
    have hd : decodeStoreWorldAt code st.pc = some (.storeMem .u64, 4) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    have hstep := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) (.storeMem hrun hd hauth)
    simp only [nonCallStepEvents, hd] at hstep
    exact execStoreWorldLinkedWithEvents_single hstep

private theorem ev_exec_storeBECore {cfg : ProtectedEventConfig} {code : List UInt8}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {st : CallLinkState} {sw : StoreWidth}
    (hrun : st.halted = false)
    (hb : hasBytesAt code st.pc (storeBECoreBytes sw))
    (hauth : inAnyRangeSpanB (st.rdi + st.rcx) sw.byteWidth st.writable = true) :
    ExecStoreWorldLinkedWithEvents cfg code callees havoc (storeBESteps sw - 3) (storeBESteps sw - 3)
      (protectedWriteEvents cfg.protectedRegions (st.rdi + st.rcx) sw.byteWidth (storeBEWrittenVal sw st.rax)) st
      { st with rax := storeBEWrittenVal sw st.rax,
                mem := writeStoreWidthBE st.mem (st.rdi + st.rcx) sw st.rax,
                pc := st.pc + (storeBECoreBytes sw).length } := by
  cases sw with
  | u8 =>
    have hd : decodeStoreWorldAt code st.pc = some (.storeMem .u8, 3) := by unfold decodeStoreWorldAt; rw [hb]; rfl
    have hstep := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc) (.storeMem hrun hd hauth)
    simp only [nonCallStepEvents, hd] at hstep
    exact execStoreWorldLinkedWithEvents_single hstep
  | u16 =>
    have ⟨h1, h2⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x86, 0xe0] ++ [0x66, 0x89, 0x04, 0x0f]) from hb)
    have h2' : hasBytesAt code (st.pc + 2) [0x66, 0x89, 0x04, 0x0f] := by simpa using h2
    have d1 : decodeStoreWorldAt code st.pc = some (.bswap16Ax, 2) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 2) = some (.storeMem .u16, 4) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.bswap16Ax hrun d1) (by simp only [nonCallStepEvents, d1])
    have s2 := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc)
      (.storeMem (st := { st with rax := bswap16In64 st.rax, pc := st.pc + 2 }) hrun d2 hauth)
    simp only [nonCallStepEvents, d2] at s2
    have hx := ev_step_nil s1 (execStoreWorldLinkedWithEvents_single s2)
    rw [show writeStoreWidth st.mem (st.rdi + st.rcx) .u16 (bswap16In64 st.rax) =
          writeU16 st.mem (st.rdi + st.rcx) (BitVec.extractLsb' 0 16 (bswap16In64 st.rax)) from rfl,
        writeU16_bswap16, show st.pc + 2 + 4 = st.pc + (storeBECoreBytes .u16).length by rfl] at hx
    exact hx
  | u32 =>
    have ⟨h1, h2⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x0f, 0xc8] ++ [0x89, 0x04, 0x0f]) from hb)
    have h2' : hasBytesAt code (st.pc + 2) [0x89, 0x04, 0x0f] := by simpa using h2
    have d1 : decodeStoreWorldAt code st.pc = some (.bswap32Eax, 2) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 2) = some (.storeMem .u32, 3) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.bswap32Eax hrun d1) (by simp only [nonCallStepEvents, d1])
    have s2 := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc)
      (.storeMem (st := { st with rax := bswap32Zext64 st.rax, pc := st.pc + 2 }) hrun d2 hauth)
    simp only [nonCallStepEvents, d2] at s2
    have hx := ev_step_nil s1 (execStoreWorldLinkedWithEvents_single s2)
    rw [show writeStoreWidth st.mem (st.rdi + st.rcx) .u32 (bswap32Zext64 st.rax) =
          writeU32 st.mem (st.rdi + st.rcx) (BitVec.extractLsb' 0 32 (bswap32Zext64 st.rax)) from rfl,
        writeU32_bswap32, show st.pc + 2 + 3 = st.pc + (storeBECoreBytes .u32).length by rfl] at hx
    exact hx
  | u64 =>
    have ⟨h1, h2⟩ := hasBytesAt_append.mp (show hasBytesAt code st.pc ([0x48, 0x0f, 0xc8] ++ [0x48, 0x89, 0x04, 0x0f]) from hb)
    have h2' : hasBytesAt code (st.pc + 3) [0x48, 0x89, 0x04, 0x0f] := by simpa using h2
    have d1 : decodeStoreWorldAt code st.pc = some (.bswap64Rax, 3) := by unfold decodeStoreWorldAt; rw [h1]; rfl
    have d2 : decodeStoreWorldAt code (st.pc + 3) = some (.storeMem .u64, 4) := by unfold decodeStoreWorldAt; rw [h2']; rfl
    have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc) (.bswap64Rax hrun d1) (by simp only [nonCallStepEvents, d1])
    have s2 := StepStoreWorldLinkedWithEvents.callerInstr (cfg := cfg) (callees := callees) (havoc := havoc)
      (.storeMem (st := { st with rax := bswap64 st.rax, pc := st.pc + 3 }) hrun d2 hauth)
    simp only [nonCallStepEvents, d2] at s2
    have hx := ev_step_nil s1 (execStoreWorldLinkedWithEvents_single s2)
    rw [show writeStoreWidth st.mem (st.rdi + st.rcx) .u64 (bswap64 st.rax) = writeU64 st.mem (st.rdi + st.rcx) (bswap64 st.rax) from rfl,
        writeU64_bswap64, show st.pc + 3 + 4 = st.pc + (storeBECoreBytes .u64).length by rfl] at hx
    exact hx

private theorem ev_validateCallArgs_pc_cursor {code : List UInt8} {numSlots : Nat}
    (regs : List SlotReg) :
    ∀ (args : List Nat)
      (cur cur' : List UInt8) (rest rest' : List (List UInt8)) (pc pc' : Nat),
      CursorMatches code cur rest pc →
      validateCallArgs numSlots regs args cur rest pc = .ok cur' rest' pc' →
      CursorMatches code cur' rest' pc' ∧ pc' = pc + 8 * args.length ∧
      (∀ s ∈ args, s < numSlots) ∧ args.length ≤ regs.length := by
  induction regs with
  | nil =>
    intro args cur cur' rest rest' pc pc' hm hv
    cases args with
    | nil =>
      simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
      rcases hv with ⟨rfl, rfl, rfl⟩
      exact ⟨hm, rfl, (fun _ h => by cases h), Nat.zero_le _⟩
    | cons _ _ => simp [validateCallArgs] at hv
  | cons r rs ih =>
    intro args cur cur' rest rest' pc pc' hm hv
    cases args with
    | nil =>
      simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
      rcases hv with ⟨rfl, rfl, rfl⟩
      exact ⟨hm, rfl, (fun _ h => by cases h), Nat.zero_le _⟩
    | cons s ss =>
      unfold validateCallArgs at hv; split at hv
      · rename_i hs
        cases hc : consumeBytesAt (loadSlotBytes r s) cur rest pc with
        | err => rw [hc] at hv; cases hv
        | ok c1 r1 p1 =>
          rw [hc] at hv
          rcases ev_cursorMatches_consumeAt hm hc with ⟨_, hm1, hp1, _⟩
          rcases ih ss c1 cur' r1 rest' p1 pc' hm1 hv with ⟨hm', hp', hall, hlen⟩
          have hls : (loadSlotBytes r s).length = 8 := by cases r <;> rfl
          refine ⟨hm', by simp [hp1, hp']; omega, ?_, by simp; omega⟩
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hs
          · exact hall x hx'
      · cases hv

private theorem ev_validateStoreWorldStmt_pc_cursor {code : List UInt8} {numSlots : Nat}
    {linkTable : List LinkEntry} (stmt : StoreWorldStmt) :
    ∀ (cur cur' : List UInt8) (rest rest' : List (List UInt8)) (pc pc' : Nat),
      CursorMatches code cur rest pc →
      validateStoreWorldStmt numSlots linkTable stmt cur rest pc = .ok cur' rest' pc' →
      CursorMatches code cur' rest' pc' ∧ pc' = pc + swStmtByteLen stmt := by
  induction stmt with
  | nop =>
    intro cur cur' rest rest' pc pc' hm hv
    simp only [validateStoreWorldStmt, ScanResPc.ok.injEq] at hv
    rcases hv with ⟨rfl, rfl, rfl⟩; exact ⟨hm, rfl⟩
  | setConst _ _ | copy _ _ =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · rcases ev_cursorMatches_consumeAt hm hv with ⟨_, hm', hpc', _⟩
      exact ⟨hm', by simpa [swStmtByteLen] using hpc'⟩
    · cases hv
  | binOp _ _ _ _ | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _ =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · rcases ev_cursorMatches_consumeAt hm hv with ⟨_, hm', hpc', _⟩
      exact ⟨hm', by simp [swStmtByteLen, hpc']; omega⟩
    · cases hv
  | call _ cIdx _ args | callSW _ cIdx _ args =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · cases hget : linkTable[cIdx]? with
      | none => rw [hget] at hv; cases hv
      | some e =>
        rw [hget] at hv; dsimp only at hv; split at hv
        · cases ha : validateCallArgs numSlots callArgRegs args cur rest pc with
          | err => rw [ha] at hv; cases hv
          | ok c1 r1 p1 =>
            rw [ha] at hv; dsimp only at hv; split at hv
            · rcases ev_validateCallArgs_pc_cursor callArgRegs args cur c1 rest r1 pc p1 hm ha with ⟨hm1, hp1, _, _⟩
              rcases ev_cursorMatches_consumeAt hm1 hv with ⟨_, hm', hpc', _⟩
              exact ⟨hm', by simp [swStmtByteLen, hpc', hp1]; omega⟩
            · cases hv
        · cases hv
    · cases hv
  | ifNz _ t e iht ihe =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · dsimp only at hv; split at hv
      · cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at hv; cases hv
        | ok c1 r1 p1 =>
          rw [h1] at hv; dsimp only at hv
          rcases ev_cursorMatches_consumeAt hm h1 with ⟨_, hm1, hp1, _⟩
          cases h2 : validateStoreWorldStmt numSlots linkTable t c1 r1 p1 with
          | err => rw [h2] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h2] at hv; dsimp only at hv; split at hv
            · rcases iht c1 c2 r1 r2 p1 p2 hm1 h2 with ⟨hm2, hp2⟩
              cases h3 : consumeBytesAt _ c2 r2 p2 with
              | err => rw [h3] at hv; cases hv
              | ok c3 r3 p3 =>
                rw [h3] at hv; dsimp only at hv
                rcases ev_cursorMatches_consumeAt hm2 h3 with ⟨_, hm3, hp3, _⟩
                cases h4 : validateStoreWorldStmt numSlots linkTable e c3 r3 p3 with
                | err => rw [h4] at hv; cases hv
                | ok c4 r4 p4 =>
                  rw [h4] at hv; dsimp only at hv; split at hv
                  · injection hv with hc hr hp; subst hc; subst hr; subst hp
                    rcases ihe c3 c4 r3 r4 p3 p4 hm3 h4 with ⟨hm4, hp4⟩
                    exact ⟨hm4, by simp [swStmtByteLen, hp4, hp3, hp2, hp1]; omega⟩
                  · cases hv
            · cases hv
      · cases hv
    · cases hv
  | forLoop _ _ body ihb =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv; split at hv
    · dsimp only at hv; split at hv
      · cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at hv; cases hv
        | ok c1 r1 p1 =>
          rw [h1] at hv; dsimp only at hv
          rcases ev_cursorMatches_consumeAt hm h1 with ⟨_, hm1, hp1, _⟩
          cases h2 : validateStoreWorldStmt numSlots linkTable body c1 r1 p1 with
          | err => rw [h2] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h2] at hv; dsimp only at hv; split at hv
            · rcases ihb c1 c2 r1 r2 p1 p2 hm1 h2 with ⟨hm2, hp2⟩
              rcases ev_cursorMatches_consumeAt hm2 hv with ⟨_, hm3, hp3, _⟩
              exact ⟨hm3, by simp [swStmtByteLen, hp3, hp2, hp1]; omega⟩
            · cases hv
      · cases hv
    · cases hv
  | pair s1 s2 ih1 ih2 =>
    intro cur cur' rest rest' pc pc' hm hv
    unfold validateStoreWorldStmt at hv
    cases h1 : validateStoreWorldStmt numSlots linkTable s1 cur rest pc with
    | err => rw [h1] at hv; cases hv
    | ok c1 r1 p1 =>
      rw [h1] at hv
      rcases ih1 cur c1 rest r1 pc p1 hm h1 with ⟨hm1, hp1⟩
      rcases ih2 c1 cur' r1 rest' p1 pc' hm1 hv with ⟨hm2, hp2⟩
      exact ⟨hm2, by simp [swStmtByteLen, hp2, hp1]; omega⟩

private theorem ev_validateCallArgs_exec {cfg : ProtectedEventConfig} {code : List UInt8}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc} {numSlots : Nat}
    (hbound : 8 * numSlots < 2 ^ 32) (defInit : List Nat)
    (args : List Nat) (cur cur' : List UInt8) (rest rest' : List (List UInt8))
    (pc pc' : Nat) (env : SlotEnv) (st : CallLinkState)
    (hm : CursorMatches code cur rest pc)
    (hv : validateCallArgs numSlots callArgRegs args cur rest pc = .ok cur' rest' pc')
    (hargs_def : ∀ s ∈ args, s ∈ defInit)
    (hrun : st.halted = false) (hpc : st.pc = pc)
    (halloc : 8 * numSlots ≤ st.stackAlloc)
    (hfm : FrameMatches numSlots defInit st.rsp st.stackMem env) :
    ∃ (rdi' rsi' rdx' rcx' : BitVec 64),
      (0 < args.length → rdi' = evalArgAt env args 0) ∧
      (1 < args.length → rsi' = evalArgAt env args 1) ∧
      (2 < args.length → rdx' = evalArgAt env args 2) ∧
      (3 < args.length → rcx' = evalArgAt env args 3) ∧
      ExecStoreWorldLinkedWithEvents cfg code callees havoc args.length args.length [] st
        { st with rdi := rdi', rsi := rsi', rdx := rdx', rcx := rcx', pc := pc' } := by
  subst hpc
  match args with
  | [] =>
    simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
    rcases hv with ⟨_, _, rfl⟩
    exact ⟨st.rdi, st.rsi, st.rdx, st.rcx, fun h => by simp at h, fun h => by simp at h,
      fun h => by simp at h, fun h => by simp at h, .zero st⟩
  | [s0] =>
    unfold callArgRegs validateCallArgs at hv; split at hv
    · rename_i hs0
      cases h0 : consumeBytesAt (loadSlotBytes .rdi s0) cur rest st.pc with
      | err => rw [h0] at hv; cases hv
      | ok c1 r1 p1 =>
        rw [h0] at hv; simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
        rcases hv with ⟨_, _, rfl⟩
        rcases ev_cursorMatches_consumeAt hm h0 with ⟨hb0, _, hp1, _⟩
        have d0 := ev_decode_loadSlot hb0 (by omega)
        have hstep := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
          (.loadSlot hrun d0 (by omega)) (by simp only [nonCallStepEvents, d0])
        rw [hfm s0 hs0 (hargs_def s0 (by simp))] at hstep
        refine ⟨env s0, st.rsi, st.rdx, st.rcx, fun _ => rfl, fun h => by simp at h,
          fun h => by simp at h, fun h => by simp at h, ?_⟩
        simpa [setSlotReg, hp1] using execStoreWorldLinkedWithEvents_single hstep
    · cases hv
  | [s0, s1] =>
    unfold callArgRegs validateCallArgs at hv; split at hv
    · rename_i hs0
      cases h0 : consumeBytesAt (loadSlotBytes .rdi s0) cur rest st.pc with
      | err => rw [h0] at hv; cases hv
      | ok c1 r1 p1 =>
        rw [h0] at hv; dsimp only at hv; unfold validateCallArgs at hv; split at hv
        · rename_i hs1
          cases h1 : consumeBytesAt (loadSlotBytes .rsi s1) c1 r1 p1 with
          | err => rw [h1] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h1] at hv; simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
            rcases hv with ⟨_, _, rfl⟩
            rcases ev_cursorMatches_consumeAt hm h0 with ⟨hb0, hm1, hp1, _⟩
            rcases ev_cursorMatches_consumeAt hm1 h1 with ⟨hb1, _, hp2, _⟩
            have d0 := ev_decode_loadSlot hb0 (by omega)
            have d1 := ev_decode_loadSlot hb1 (by omega)
            have st0 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
              (.loadSlot hrun d0 (by omega)) (by simp only [nonCallStepEvents, d0])
            rw [hfm s0 hs0 (hargs_def s0 (by simp))] at st0
            have st1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
              (.loadSlot (st := { st with rdi := env s0, pc := p1 }) hrun d1 (by dsimp only; omega))
              (by simp only [nonCallStepEvents, d1])
            rw [hfm s1 hs1 (hargs_def s1 (by simp))] at st1
            refine ⟨env s0, env s1, st.rdx, st.rcx, fun _ => rfl, fun _ => rfl,
              fun h => by simp at h, fun h => by simp at h, ?_⟩
            rw [show st.pc + 8 = p1 by simpa using hp1.symm] at st0
            rw [show p1 + 8 = p2 by simpa using hp2.symm] at st1
            simpa using ExecStoreWorldLinkedWithEvents.step st0 (execStoreWorldLinkedWithEvents_single st1)
        · cases hv
    · cases hv
  | [s0, s1, s2] =>
    unfold callArgRegs validateCallArgs at hv; split at hv
    · rename_i hs0
      cases h0 : consumeBytesAt (loadSlotBytes .rdi s0) cur rest st.pc with
      | err => rw [h0] at hv; cases hv
      | ok c1 r1 p1 =>
        rw [h0] at hv; dsimp only at hv; unfold validateCallArgs at hv; split at hv
        · rename_i hs1
          cases h1 : consumeBytesAt (loadSlotBytes .rsi s1) c1 r1 p1 with
          | err => rw [h1] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h1] at hv; dsimp only at hv; unfold validateCallArgs at hv; split at hv
            · rename_i hs2
              cases h2 : consumeBytesAt (loadSlotBytes .rdx s2) c2 r2 p2 with
              | err => rw [h2] at hv; cases hv
              | ok c3 r3 p3 =>
                rw [h2] at hv; simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
                rcases hv with ⟨_, _, rfl⟩
                rcases ev_cursorMatches_consumeAt hm h0 with ⟨hb0, hm1, hp1, _⟩
                rcases ev_cursorMatches_consumeAt hm1 h1 with ⟨hb1, hm2, hp2, _⟩
                rcases ev_cursorMatches_consumeAt hm2 h2 with ⟨hb2, _, hp3, _⟩
                have d0 := ev_decode_loadSlot hb0 (by omega)
                have d1 := ev_decode_loadSlot hb1 (by omega)
                have d2 := ev_decode_loadSlot hb2 (by omega)
                have st0 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                  (.loadSlot hrun d0 (by omega)) (by simp only [nonCallStepEvents, d0])
                rw [hfm s0 hs0 (hargs_def s0 (by simp))] at st0
                have st1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                  (.loadSlot (st := { st with rdi := env s0, pc := p1 }) hrun d1 (by dsimp only; omega))
                  (by simp only [nonCallStepEvents, d1])
                rw [hfm s1 hs1 (hargs_def s1 (by simp))] at st1
                have st2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                  (.loadSlot (st := { st with rdi := env s0, rsi := env s1, pc := p2 }) hrun d2 (by dsimp only; omega))
                  (by simp only [nonCallStepEvents, d2])
                rw [hfm s2 hs2 (hargs_def s2 (by simp))] at st2
                refine ⟨env s0, env s1, env s2, st.rcx, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun h => by simp at h, ?_⟩
                rw [show st.pc + 8 = p1 by simpa using hp1.symm] at st0
                rw [show p1 + 8 = p2 by simpa using hp2.symm] at st1
                rw [show p2 + 8 = p3 by simpa using hp3.symm] at st2
                simpa using ExecStoreWorldLinkedWithEvents.step st0 (.step st1 (execStoreWorldLinkedWithEvents_single st2))
            · cases hv
        · cases hv
    · cases hv
  | [s0, s1, s2, s3] =>
    unfold callArgRegs validateCallArgs at hv; split at hv
    · rename_i hs0
      cases h0 : consumeBytesAt (loadSlotBytes .rdi s0) cur rest st.pc with
      | err => rw [h0] at hv; cases hv
      | ok c1 r1 p1 =>
        rw [h0] at hv; dsimp only at hv; unfold validateCallArgs at hv; split at hv
        · rename_i hs1
          cases h1 : consumeBytesAt (loadSlotBytes .rsi s1) c1 r1 p1 with
          | err => rw [h1] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h1] at hv; dsimp only at hv; unfold validateCallArgs at hv; split at hv
            · rename_i hs2
              cases h2 : consumeBytesAt (loadSlotBytes .rdx s2) c2 r2 p2 with
              | err => rw [h2] at hv; cases hv
              | ok c3 r3 p3 =>
                rw [h2] at hv; dsimp only at hv; unfold validateCallArgs at hv; split at hv
                · rename_i hs3
                  cases h3 : consumeBytesAt (loadSlotBytes .rcx s3) c3 r3 p3 with
                  | err => rw [h3] at hv; cases hv
                  | ok c4 r4 p4 =>
                    rw [h3] at hv; simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
                    rcases hv with ⟨_, _, rfl⟩
                    rcases ev_cursorMatches_consumeAt hm h0 with ⟨hb0, hm1, hp1, _⟩
                    rcases ev_cursorMatches_consumeAt hm1 h1 with ⟨hb1, hm2, hp2, _⟩
                    rcases ev_cursorMatches_consumeAt hm2 h2 with ⟨hb2, hm3, hp3, _⟩
                    rcases ev_cursorMatches_consumeAt hm3 h3 with ⟨hb3, _, hp4, _⟩
                    have d0 := ev_decode_loadSlot hb0 (by omega)
                    have d1 := ev_decode_loadSlot hb1 (by omega)
                    have d2 := ev_decode_loadSlot hb2 (by omega)
                    have d3 := ev_decode_loadSlot hb3 (by omega)
                    have st0 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                      (.loadSlot hrun d0 (by omega)) (by simp only [nonCallStepEvents, d0])
                    rw [hfm s0 hs0 (hargs_def s0 (by simp))] at st0
                    have st1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                      (.loadSlot (st := { st with rdi := env s0, pc := p1 }) hrun d1 (by dsimp only; omega))
                      (by simp only [nonCallStepEvents, d1])
                    rw [hfm s1 hs1 (hargs_def s1 (by simp))] at st1
                    have st2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                      (.loadSlot (st := { st with rdi := env s0, rsi := env s1, pc := p2 }) hrun d2 (by dsimp only; omega))
                      (by simp only [nonCallStepEvents, d2])
                    rw [hfm s2 hs2 (hargs_def s2 (by simp))] at st2
                    have st3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                      (.loadSlot (st := { st with rdi := env s0, rsi := env s1, rdx := env s2, pc := p3 }) hrun d3 (by dsimp only; omega))
                      (by simp only [nonCallStepEvents, d3])
                    rw [hfm s3 hs3 (hargs_def s3 (by simp))] at st3
                    refine ⟨env s0, env s1, env s2, env s3, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
                    rw [show st.pc + 8 = p1 by simpa using hp1.symm] at st0
                    rw [show p1 + 8 = p2 by simpa using hp2.symm] at st1
                    rw [show p2 + 8 = p3 by simpa using hp3.symm] at st2
                    rw [show p3 + 8 = p4 by simpa using hp4.symm] at st3
                    simpa using ExecStoreWorldLinkedWithEvents.step st0 (.step st1 (.step st2 (execStoreWorldLinkedWithEvents_single st3)))
                · cases hv
            · cases hv
        · cases hv
    · cases hv
  | _ :: _ :: _ :: _ :: _ :: _ =>
    have ⟨_, _, _, hle⟩ := ev_validateCallArgs_pc_cursor callArgRegs _ cur cur' rest rest' st.pc pc' hm hv
    simp [callArgRegs] at hle

private theorem ev_rsp_aligned_after_prologue (rsp0 : BitVec 64) (frameBytes : Nat)
    (halign : rsp0.toNat % 16 = 8) (hfr : frameBytes % 16 = 0) :
    (rsp0 - 8#64 - BitVec.ofNat 64 frameBytes).toNat % 16 = 0 := by
  have h1 := BitVec.toNat_sub rsp0 8#64
  have h2 := BitVec.toNat_sub (rsp0 - 8#64) (BitVec.ofNat 64 frameBytes)
  have h3 := BitVec.toNat_ofNat frameBytes 64
  have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
  have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
  omega

private theorem ev_exec_prologue {cfg : ProtectedEventConfig} {code : List UInt8}
    {callees : List LinkedCallee} {havoc : Nat → CallerSavedHavoc}
    {frameBytes numSlots stackLimit : Nat}
    {init : MemAbiInitState} {writable : List MemRange} {stackMem0 : Mem}
    (hbPro : hasBytesAt code 0 (prologueBytes frameBytes))
    (h4slots : 4 ≤ numSlots) (h8slots : 8 * numSlots ≤ frameBytes)
    (hfr_lt : frameBytes < 2 ^ 31) (hlimF : 8 + frameBytes ≤ stackLimit) :
    ∃ s6 : CallLinkState,
      ExecStoreWorldLinkedWithEvents cfg code callees havoc 6 6 []
        (initCallLinkState init writable stackLimit stackMem0) s6 ∧
      s6.halted = false ∧ s6.pc = 40 ∧
      s6.rsp = init.rsp0 - 8#64 - BitVec.ofNat 64 frameBytes ∧
      s6.rbx = init.rbx0 ∧ s6.rbp = init.rbp0 ∧
      s6.r12 = init.r12_0 ∧ s6.r13 = init.r13_0 ∧ s6.r14 = init.r14_0 ∧ s6.r15 = init.r15_0 ∧
      s6.rsp0 = init.rsp0 ∧ s6.stackDepth = 8 + frameBytes ∧
      s6.stackAlloc = frameBytes ∧ s6.stackLimit = stackLimit ∧
      s6.maxStackUsed = 8 + frameBytes ∧ s6.savedRbx = [init.rbx0] ∧
      s6.readable = init.readable ∧ s6.writable = writable ∧
      s6.retPc = init.retAddr ∧ s6.mem = init.mem0 ∧
      FrameMatches numSlots [0, 1, 2, 3] s6.rsp s6.stackMem (initSlotEnv init.rdi init.rsi init.rdx init.rcx) := by
  have ⟨h_push, h_p1⟩ := hasBytesAt_append.mp (show hasBytesAt code 0
    ([0x53] ++ (([0x48, 0x81, 0xec] ++ u32le frameBytes) ++
      (storeSlotBytes .rdi 0 ++ (storeSlotBytes .rsi 1 ++ (storeSlotBytes .rdx 2 ++ storeSlotBytes .rcx 3)))))
    from by simpa [prologueBytes, List.append_assoc] using hbPro)
  have ⟨h_sub, h_p2⟩ := hasBytesAt_append.mp h_p1
  have ⟨h_s0, h_p3⟩ := hasBytesAt_append.mp h_p2
  have ⟨h_s1, h_p4⟩ := hasBytesAt_append.mp h_p3
  have ⟨h_s2, h_s3⟩ := hasBytesAt_append.mp h_p4
  have h_sub' : hasBytesAt code 1 ([0x48, 0x81, 0xec] ++ u32le frameBytes) := by simpa using h_sub
  have dPush : decodeStoreWorldAt code 0 = some (.base .pushRbx, 1) := by unfold decodeStoreWorldAt; rw [h_push]; rfl
  have dSub : decodeStoreWorldAt code 1 = some (.base (.subRspImm32 frameBytes), 7) := by
    unfold decodeStoreWorldAt; rw [h_sub']
    have hle := leBytesToU32_u32le frameBytes (by omega)
    have hmod : (BitVec.ofNat 32 frameBytes).toNat = frameBytes := by
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : frameBytes < 2 ^ 32)]
    simp only [u32le, List.cons_append, List.nil_append]
    rw [ev_decode_subRsp_raw, hle, hmod]
  have hd_s0 : decodeStoreWorldAt code 8 = some (.base (.storeSlot .rdi 0), 8) := by
    simpa [List.length_append] using ev_decode_storeSlot h_s0 (by omega)
  have hd_s1 : decodeStoreWorldAt code 16 = some (.base (.storeSlot .rsi 8), 8) := by
    simpa [List.length_append] using ev_decode_storeSlot h_s1 (by omega)
  have hd_s2 : decodeStoreWorldAt code 24 = some (.base (.storeSlot .rdx 16), 8) := by
    simpa [List.length_append] using ev_decode_storeSlot h_s2 (by omega)
  have hd_s3 : decodeStoreWorldAt code 32 = some (.base (.storeSlot .rcx 24), 8) := by
    simpa [List.length_append] using ev_decode_storeSlot h_s3 (by omega)
  let s0 := initCallLinkState init writable stackLimit stackMem0
  let rsp2 := init.rsp0 - 8#64 - BitVec.ofNat 64 frameBytes
  let sm1 := writeU64 stackMem0 (rsp2 + BitVec.ofNat 64 0) init.rdi
  let sm2 := writeU64 sm1 (rsp2 + BitVec.ofNat 64 8) init.rsi
  let sm3 := writeU64 sm2 (rsp2 + BitVec.ofNat 64 16) init.rdx
  let sm4 := writeU64 sm3 (rsp2 + BitVec.ofNat 64 24) init.rcx
  let s1 : CallLinkState := { s0 with rsp := init.rsp0 - 8#64, stackDepth := 8, maxStackUsed := 8, savedRbx := [init.rbx0], pc := 1 }
  let s2 : CallLinkState := { s0 with rsp := rsp2, stackDepth := 8 + frameBytes, stackAlloc := frameBytes, maxStackUsed := 8 + frameBytes, savedRbx := [init.rbx0], pc := 8 }
  let s3 : CallLinkState := { s0 with rsp := rsp2, stackMem := sm1, stackDepth := 8 + frameBytes, stackAlloc := frameBytes, maxStackUsed := 8 + frameBytes, savedRbx := [init.rbx0], pc := 16 }
  let s4 : CallLinkState := { s0 with rsp := rsp2, stackMem := sm2, stackDepth := 8 + frameBytes, stackAlloc := frameBytes, maxStackUsed := 8 + frameBytes, savedRbx := [init.rbx0], pc := 24 }
  let s5 : CallLinkState := { s0 with rsp := rsp2, stackMem := sm3, stackDepth := 8 + frameBytes, stackAlloc := frameBytes, maxStackUsed := 8 + frameBytes, savedRbx := [init.rbx0], pc := 32 }
  let s6 : CallLinkState := { s0 with rsp := rsp2, stackMem := sm4, stackDepth := 8 + frameBytes, stackAlloc := frameBytes, maxStackUsed := 8 + frameBytes, savedRbx := [init.rbx0], pc := 40 }
  have sp1 : StepStoreWorldLinkedWithEvents cfg code callees havoc 1 [] s0 s1 :=
    ev_step_nonMem (.pushRbx (st := s0) rfl dPush (by dsimp only [s0, initCallLinkState]; omega))
      (by simp only [nonCallStepEvents, s0, initCallLinkState, dPush])
  have sp2 : StepStoreWorldLinkedWithEvents cfg code callees havoc 1 [] s1 s2 := by
    have hm : Nat.max 8 (8 + frameBytes) = 8 + frameBytes := Nat.max_eq_right (Nat.le_add_right 8 frameBytes)
    have h := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
      (.subRspImm32 (st := s1) rfl dSub (by dsimp only [s1, s0, initCallLinkState]; omega))
      (by simp only [nonCallStepEvents, s1, dSub])
    simpa [s2, s1, s0, rsp2, initCallLinkState, hm] using h
  have sp3 : StepStoreWorldLinkedWithEvents cfg code callees havoc 1 [] s2 s3 := by
    have h := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
      (.storeSlot (st := s2) rfl hd_s0 (by dsimp only [s2]; omega))
      (by simp only [nonCallStepEvents, s2, hd_s0])
    simpa [s3, s2, s0, sm1, initCallLinkState, getSlotReg] using h
  have sp4 : StepStoreWorldLinkedWithEvents cfg code callees havoc 1 [] s3 s4 := by
    have h := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
      (.storeSlot (st := s3) rfl hd_s1 (by dsimp only [s3]; omega))
      (by simp only [nonCallStepEvents, s3, hd_s1])
    simpa [s4, s3, s0, sm2, initCallLinkState, getSlotReg] using h
  have sp5 : StepStoreWorldLinkedWithEvents cfg code callees havoc 1 [] s4 s5 := by
    have h := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
      (.storeSlot (st := s4) rfl hd_s2 (by dsimp only [s4]; omega))
      (by simp only [nonCallStepEvents, s4, hd_s2])
    simpa [s5, s4, s0, sm3, initCallLinkState, getSlotReg] using h
  have sp6 : StepStoreWorldLinkedWithEvents cfg code callees havoc 1 [] s5 s6 := by
    have h := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
      (.storeSlot (st := s5) rfl hd_s3 (by dsimp only [s5]; omega))
      (by simp only [nonCallStepEvents, s5, hd_s3])
    simpa [s6, s5, s0, sm4, initCallLinkState, getSlotReg] using h
  have hfmEmpty : FrameMatches numSlots [] rsp2 stackMem0 (fun _ => 0#64) :=
    fun _ _ h => by cases h
  have hfm0 := ev_frameMatches_update hfmEmpty (by omega : 0 < numSlots) (by omega) (v := init.rdi)
  have hfm1 := ev_frameMatches_update hfm0 (by omega : 1 < numSlots) (by omega) (v := init.rsi)
  have hfm2 := ev_frameMatches_update hfm1 (by omega : 2 < numSlots) (by omega) (v := init.rdx)
  have hfm3 := ev_frameMatches_update hfm2 (by omega : 3 < numSlots) (by omega) (v := init.rcx)
  refine ⟨s6, ev_step_nil sp1 (ev_step_nil sp2 (ev_step_nil sp3 (ev_step_nil sp4 (ev_step_nil sp5 (execStoreWorldLinkedWithEvents_single sp6))))),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro s hs hmem
  dsimp only [s6, sm4, sm3, sm2, sm1]
  have hmem' : s ∈ addUniqueNat 3 (addUniqueNat 2 (addUniqueNat 1 (addUniqueNat 0 []))) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl <;> decide
  rw [hfm3 s hs hmem']
  match s with | 0 | 1 | 2 | 3 | _ + 4 => simp [updateSlot, initSlotEnv]

private theorem ev_le_nat_max_left (a b : Nat) : a ≤ Nat.max a b := Nat.le_max_left a b
private theorem ev_le_nat_max_right (a b : Nat) : b ≤ Nat.max a b := Nat.le_max_right a b
private theorem ev_nat_max_le {a b c : Nat} (h1 : a ≤ c) (h2 : b ≤ c) : Nat.max a b ≤ c := Nat.max_le.mpr ⟨h1, h2⟩

/-- Core inductive machine-event refinement for ANY `StoreWorldStmt` validated inside `linkedImage`:
directly produces `ExecStoreWorldLinkedWithEvents` whose instruction-derived event trace equals
the EXACT source trace `(evalStoreWorldStmtWithEvents cfg linkTable stmt env { mem := st.mem }).2.2`! -/
private theorem validateStoreWorldStmt_linked_events_sound
    {cfg : ProtectedEventConfig} {linkedImage : List UInt8} {numSlots : Nat}
    {callees : List LinkedCallee}
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hcalleeBytes : ∀ lc ∈ callees, hasBytesAt linkedImage lc.targetOff lc.calleeBytes)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (hcfgArity : CalleeEventsArityOk cfg (callees.map LinkedCallee.toLinkEntry))
    (hbound : 8 * numSlots < 2 ^ 32)
    (stmt : StoreWorldStmt) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    ∀ (defInit defInit' : List Nat) (cur cur' : List UInt8) (rest rest' : List (List UInt8)) (pc pc' : Nat),
      checkSWStmtDefInit defInit stmt = some defInit' →
      CursorMatches linkedImage cur rest pc →
      validateStoreWorldStmt numSlots linkTable stmt cur rest pc = .ok cur' rest' pc' →
      ∀ (havoc : Nat → CallerSavedHavoc) (env : SlotEnv) (st : CallLinkState),
        st.halted = false →
        st.pc = pc →
        st.rsp.toNat % 16 = 0 →
        8 * numSlots ≤ st.stackAlloc →
        st.stackDepth + swMaxCalleeCallStack linkTable stmt ≤ st.stackLimit →
        FrameMatches numSlots defInit st.rsp st.stackMem env →
        SWStmtSafe linkTable st.readable st.writable stmt env { mem := st.mem } →
        let res := evalStoreWorldStmtWithEvents cfg linkTable stmt env { mem := st.mem }
        ∃ (steps totalSteps : Nat) (st' : CallLinkState),
          ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc steps totalSteps res.2.2 st st' ∧
          steps ≤ evalSWStmtStepBound linkTable stmt env { mem := st.mem } ∧
          totalSteps ≤ evalSWStmtInclusiveStepBound linkTable stmt env { mem := st.mem } ∧
          st'.halted = false ∧
          st'.pc = pc' ∧
          st'.rsp = st.rsp ∧
          st'.rbx = st.rbx ∧ st'.rbp = st.rbp ∧
          st'.r12 = st.r12 ∧ st'.r13 = st.r13 ∧ st'.r14 = st.r14 ∧ st'.r15 = st.r15 ∧
          st'.rsp0 = st.rsp0 ∧ st'.stackDepth = st.stackDepth ∧
          st'.stackAlloc = st.stackAlloc ∧ st'.stackLimit = st.stackLimit ∧
          st'.savedRbx = st.savedRbx ∧ st'.readable = st.readable ∧
          st'.writable = st.writable ∧ st'.retPc = st.retPc ∧
          st'.maxStackUsed ≤ Nat.max st.maxStackUsed (st.stackDepth + swMaxCalleeCallStack linkTable stmt) ∧
          st'.mem = res.2.1.mem ∧
          FrameMatches numSlots defInit' st'.rsp st'.stackMem res.1 := by
  dsimp only
  let linkTable := callees.map LinkedCallee.toLinkEntry
  change ∀ (defInit defInit' : List Nat) (cur cur' : List UInt8) (rest rest' : List (List UInt8)) (pc pc' : Nat),
      checkSWStmtDefInit defInit stmt = some defInit' →
      CursorMatches linkedImage cur rest pc →
      validateStoreWorldStmt numSlots linkTable stmt cur rest pc = .ok cur' rest' pc' →
      ∀ (havoc : Nat → CallerSavedHavoc) (env : SlotEnv) (st : CallLinkState),
        st.halted = false →
        st.pc = pc →
        st.rsp.toNat % 16 = 0 →
        8 * numSlots ≤ st.stackAlloc →
        st.stackDepth + swMaxCalleeCallStack linkTable stmt ≤ st.stackLimit →
        FrameMatches numSlots defInit st.rsp st.stackMem env →
        SWStmtSafe linkTable st.readable st.writable stmt env { mem := st.mem } →
        let res := evalStoreWorldStmtWithEvents cfg linkTable stmt env { mem := st.mem }
        ∃ (steps totalSteps : Nat) (st' : CallLinkState),
          ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc steps totalSteps res.2.2 st st' ∧
          steps ≤ evalSWStmtStepBound linkTable stmt env { mem := st.mem } ∧
          totalSteps ≤ evalSWStmtInclusiveStepBound linkTable stmt env { mem := st.mem } ∧
          st'.halted = false ∧
          st'.pc = pc' ∧
          st'.rsp = st.rsp ∧
          st'.rbx = st.rbx ∧ st'.rbp = st.rbp ∧
          st'.r12 = st.r12 ∧ st'.r13 = st.r13 ∧ st'.r14 = st.r14 ∧ st'.r15 = st.r15 ∧
          st'.rsp0 = st.rsp0 ∧ st'.stackDepth = st.stackDepth ∧
          st'.stackAlloc = st.stackAlloc ∧ st'.stackLimit = st.stackLimit ∧
          st'.savedRbx = st.savedRbx ∧ st'.readable = st.readable ∧
          st'.writable = st.writable ∧ st'.retPc = st.retPc ∧
          st'.maxStackUsed ≤ Nat.max st.maxStackUsed (st.stackDepth + swMaxCalleeCallStack linkTable stmt) ∧
          st'.mem = res.2.1.mem ∧
          FrameMatches numSlots defInit' st'.rsp st'.stackMem res.1
  induction stmt with
  | nop =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef _ hv havoc env st hrun hpc _ _ _ hfm _
    simp only [checkSWStmtDefInit, Option.some.injEq] at hdef; subst hdef
    simp only [validateStoreWorldStmt, ScanResPc.ok.injEq] at hv
    rcases hv with ⟨_, _, rfl⟩
    exact ⟨0, 0, st, .zero st, Nat.le_refl _, Nat.le_refl _, hrun, hpc, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_max_left _ _, rfl, hfm⟩
  | setConst dst imm =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm _
    simp only [checkSWStmtDefInit, Option.some.injEq] at hdef; subst hdef
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hdst
      rcases ev_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h1, h2⟩ := hasBytesAt_append.mp hb
      have d1 : decodeStoreWorldAt linkedImage pc = some (.base (.movabsRax imm), 10) := by
        unfold decodeStoreWorldAt; rw [h1]
        simp only [u64le, List.cons_append, List.nil_append]
        rw [ev_decode_movabs_raw, leBytesToU64_u64le imm]
      have d2 := ev_decode_storeSlot h2 (by omega)
      subst hpc
      have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.movabsRax hrun d1) (by simp only [nonCallStepEvents, d1])
      have d2' : decodeStoreWorldAt linkedImage (st.pc + 10) = some (.base (.storeSlot .rax (8 * dst)), 8) := by
        simpa [List.length_append] using d2
      have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.storeSlot (st := { st with rax := imm, pc := st.pc + 10 }) hrun d2' (by dsimp only; omega))
        (by simp only [nonCallStepEvents, d2'])
      refine ⟨2, 2, _, ev_step_nil s1 (execStoreWorldLinkedWithEvents_single s2),
        Nat.le_refl _, Nat.le_refl _, hrun, by simp [hpc'],
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, ev_frameMatches_update hfm hdst hbound⟩
    · cases hv
  | copy dst src =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm _
    have ⟨hsrc_def, hdef_eq⟩ : src ∈ defInit ∧ defInit' = addUniqueNat dst defInit := by
      simp only [checkSWStmtDefInit] at hdef; split at hdef
      · rename_i hc; injection hdef with heq; exact ⟨List.contains_iff_mem.mp hc, heq.symm⟩
      · cases hdef
    subst hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hdst, hsrc⟩
      rcases ev_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h1, h2⟩ := hasBytesAt_append.mp hb
      have d1 := ev_decode_loadSlot h1 (by omega)
      have d2 := ev_decode_storeSlot h2 (by omega)
      subst hpc
      have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.loadSlot hrun d1 (by omega)) (by simp only [nonCallStepEvents, d1])
      rw [hfm src hsrc hsrc_def] at s1
      have d2' : decodeStoreWorldAt linkedImage (st.pc + 8) = some (.base (.storeSlot .rax (8 * dst)), 8) := by
        simpa [List.length_append] using d2
      have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.storeSlot (st := { st with rax := env src, pc := st.pc + 8 }) hrun d2' (by dsimp only; omega))
        (by simp only [nonCallStepEvents, d2'])
      refine ⟨2, 2, _, ev_step_nil s1 (execStoreWorldLinkedWithEvents_single s2),
        Nat.le_refl _, Nat.le_refl _, hrun, by simp [hpc'],
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, ev_frameMatches_update hfm hdst hbound⟩
    · cases hv
  | binOp op dst lhs rhs =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm _
    have ⟨hlhs_def, hrhs_def, hdef_eq⟩ : lhs ∈ defInit ∧ rhs ∈ defInit ∧ defInit' = addUniqueNat dst defInit := by
      simp only [checkSWStmtDefInit] at hdef; split at hdef
      · rename_i hc; simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        injection hdef with heq; exact ⟨hc.1, hc.2, heq.symm⟩
      · cases hdef
    subst hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hdst, hlhs⟩, hrhs⟩
      rcases ev_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h123, h4⟩ := hasBytesAt_append.mp hb
      have ⟨h12, h3⟩ := hasBytesAt_append.mp h123
      have ⟨h1, h2⟩ := hasBytesAt_append.mp h12
      subst hpc
      have d1 := ev_decode_loadSlot h1 (by omega)
      have d2 : decodeStoreWorldAt linkedImage (st.pc + 8) = some (.base (.loadSlot .rcx (8 * rhs)), 8) := by
        simpa using ev_decode_loadSlot h2 (by omega)
      have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.loadSlot hrun d1 (by omega)) (by simp only [nonCallStepEvents, d1])
      rw [hfm lhs hlhs hlhs_def] at s1
      have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.loadSlot (st := { st with rax := env lhs, pc := st.pc + 8 }) hrun d2 (by dsimp only; omega))
        (by simp only [nonCallStepEvents, d2])
      rw [hfm rhs hrhs hrhs_def] at s2
      have hb3 : hasBytesAt linkedImage (st.pc + 8 + 8) (binOpCoreBytes op) := by simpa [Nat.add_assoc] using h3
      rcases ev_exec_binOpCore (cfg := cfg) (callees := callees) (havoc := havoc)
        (st := { st with rax := env lhs, rcx := env rhs, pc := st.pc + 8 + 8 }) hrun hb3 with ⟨flags', ex3⟩
      have d4 := ev_decode_storeSlot h4 (by omega)
      have hd4_pc : st.pc + ((loadSlotBytes .rax lhs ++ loadSlotBytes .rcx rhs) ++ binOpCoreBytes op).length =
          st.pc + 8 + 8 + (binOpCoreBytes op).length := by simp [loadSlotBytes, u32le]; omega
      rw [hd4_pc] at d4
      have s4 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.storeSlot (st := { st with rax := evalScalarBinOp op (env lhs) (env rhs), rcx := env rhs, flags := flags', pc := st.pc + 8 + 8 + (binOpCoreBytes op).length }) hrun d4 (by dsimp only; omega))
        (by simp only [nonCallStepEvents, d4])
      have ex := ev_trans_nil_left
        (ev_step_nil s1 (execStoreWorldLinkedWithEvents_single s2))
        (ev_trans_nil_right ex3 (execStoreWorldLinkedWithEvents_single s4))
      refine ⟨2 + (binOpCoreSteps op + 1), 2 + (binOpCoreSteps op + 1), _, ex,
        by simp only [evalSWStmtStepBound]; omega,
        by simp only [evalSWStmtInclusiveStepBound]; omega, hrun,
        by simp [hpc', List.length_append]; omega,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, ev_frameMatches_update hfm hdst hbound⟩
    · cases hv
  | load rc lw dst base idx =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm hsafe
    have ⟨hbase_def, hidx_def, hdef_eq⟩ : base ∈ defInit ∧ idx ∈ defInit ∧ defInit' = addUniqueNat dst defInit := by
      simp only [checkSWStmtDefInit] at hdef; split at hdef
      · rename_i hc; simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        injection hdef with heq; exact ⟨hc.1, hc.2, heq.symm⟩
      · cases hdef
    subst hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hdst, hbase⟩, hidx⟩
      rcases ev_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h123, h4⟩ := hasBytesAt_append.mp hb
      have ⟨h12, h3⟩ := hasBytesAt_append.mp h123
      have ⟨h1, h2⟩ := hasBytesAt_append.mp h12
      subst hpc
      have d1 := ev_decode_loadSlot h1 (by omega)
      have d2 : decodeStoreWorldAt linkedImage (st.pc + 8) = some (.base (.loadSlot .rcx (8 * idx)), 8) := by
        simpa using ev_decode_loadSlot h2 (by omega)
      have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.loadSlot hrun d1 (by omega)) (by simp only [nonCallStepEvents, d1])
      rw [hfm base hbase hbase_def] at s1
      have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.loadSlot (st := { st with rdi := env base, pc := st.pc + 8 }) hrun d2 (by dsimp only; omega))
        (by simp only [nonCallStepEvents, d2])
      rw [hfm idx hidx hidx_def] at s2
      have hb3 : hasBytesAt linkedImage (st.pc + 8 + 8) (loadCoreBytes lw) := by simpa [Nat.add_assoc] using h3
      have ex3 := ev_exec_loadCore (cfg := cfg) (callees := callees) (havoc := havoc)
        (st := { st with rdi := env base, rcx := env idx, pc := st.pc + 8 + 8 }) hrun hb3 hsafe.2
      have d4 := ev_decode_storeSlot h4 (by omega)
      have hd4_pc : st.pc + ((loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx) ++ loadCoreBytes lw).length =
          st.pc + 8 + 8 + (loadCoreBytes lw).length := by simp [loadSlotBytes, u32le]; omega
      rw [hd4_pc] at d4
      have s4 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.storeSlot (st := { st with rax := readLoadWidth st.mem (env base + env idx) lw, rdi := env base, rcx := env idx, pc := st.pc + 8 + 8 + (loadCoreBytes lw).length }) hrun d4 (by dsimp only; omega))
        (by simp only [nonCallStepEvents, d4])
      have ex := ev_trans_nil_left
        (ev_step_nil s1 (execStoreWorldLinkedWithEvents_single s2))
        (ev_trans_nil_right ex3 (execStoreWorldLinkedWithEvents_single s4))
      refine ⟨4, 4, _, ex, Nat.le_refl _, Nat.le_refl _, hrun,
        by simp [hpc', List.length_append]; omega,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, ev_frameMatches_update hfm hdst hbound⟩
    · cases hv
  | loadBE rc lw dst base idx =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm hsafe
    have ⟨hbase_def, hidx_def, hdef_eq⟩ : base ∈ defInit ∧ idx ∈ defInit ∧ defInit' = addUniqueNat dst defInit := by
      simp only [checkSWStmtDefInit] at hdef; split at hdef
      · rename_i hc; simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        injection hdef with heq; exact ⟨hc.1, hc.2, heq.symm⟩
      · cases hdef
    subst hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hdst, hbase⟩, hidx⟩
      rcases ev_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h123, h4⟩ := hasBytesAt_append.mp hb
      have ⟨h12, h3⟩ := hasBytesAt_append.mp h123
      have ⟨h1, h2⟩ := hasBytesAt_append.mp h12
      subst hpc
      have d1 := ev_decode_loadSlot h1 (by omega)
      have d2 : decodeStoreWorldAt linkedImage (st.pc + 8) = some (.base (.loadSlot .rcx (8 * idx)), 8) := by
        simpa using ev_decode_loadSlot h2 (by omega)
      have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.loadSlot hrun d1 (by omega)) (by simp only [nonCallStepEvents, d1])
      rw [hfm base hbase hbase_def] at s1
      have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.loadSlot (st := { st with rdi := env base, pc := st.pc + 8 }) hrun d2 (by dsimp only; omega))
        (by simp only [nonCallStepEvents, d2])
      rw [hfm idx hidx hidx_def] at s2
      have hb3 : hasBytesAt linkedImage (st.pc + 8 + 8) (loadBECoreBytes lw) := by simpa [Nat.add_assoc] using h3
      have ex3 := ev_exec_loadBECore (cfg := cfg) (callees := callees) (havoc := havoc)
        (st := { st with rdi := env base, rcx := env idx, pc := st.pc + 8 + 8 }) hrun hb3 hsafe.2
      have d4 := ev_decode_storeSlot h4 (by omega)
      have hd4_pc : st.pc + ((loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx) ++ loadBECoreBytes lw).length =
          st.pc + 8 + 8 + (loadBECoreBytes lw).length := by simp [loadSlotBytes, u32le]; omega
      rw [hd4_pc] at d4
      have s4 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.storeSlot (st := { st with rax := readLoadWidthBE st.mem (env base + env idx) lw, rdi := env base, rcx := env idx, pc := st.pc + 8 + 8 + (loadBECoreBytes lw).length }) hrun d4 (by dsimp only; omega))
        (by simp only [nonCallStepEvents, d4])
      have ex := ev_trans_nil_left
        (ev_step_nil s1 (execStoreWorldLinkedWithEvents_single s2))
        (ev_trans_nil_right ex3 (execStoreWorldLinkedWithEvents_single s4))
      refine ⟨2 + (loadBESteps lw - 3 + 1), 2 + (loadBESteps lw - 3 + 1), _,
        ex,
        by simp only [evalSWStmtStepBound]; cases lw <;> decide,
        by simp only [evalSWStmtInclusiveStepBound]; cases lw <;> decide, hrun,
        by simp [hpc', List.length_append]; omega,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, ev_frameMatches_update hfm hdst hbound⟩
    · cases hv
  | store rc sw base idx val =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm hsafe
    have ⟨hbase_def, hidx_def, hval_def, hdef_eq⟩ : base ∈ defInit ∧ idx ∈ defInit ∧ val ∈ defInit ∧ defInit' = defInit := by
      simp only [checkSWStmtDefInit] at hdef; split at hdef
      · rename_i hc; simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        injection hdef with heq; exact ⟨hc.1.1, hc.1.2, hc.2, heq.symm⟩
      · cases hdef
    cases hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hbase, hidx⟩, hval⟩
      rcases ev_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h123, h4⟩ := hasBytesAt_append.mp hb
      have ⟨h12, h3⟩ := hasBytesAt_append.mp h123
      have ⟨h1, h2⟩ := hasBytesAt_append.mp h12
      subst hpc
      have d1 := ev_decode_loadSlot h1 (by omega)
      have d2 : decodeStoreWorldAt linkedImage (st.pc + 8) = some (.base (.loadSlot .rcx (8 * idx)), 8) := by
        simpa using ev_decode_loadSlot h2 (by omega)
      have d3 : decodeStoreWorldAt linkedImage (st.pc + 8 + 8) = some (.base (.loadSlot .rax (8 * val)), 8) := by
        simpa [Nat.add_assoc] using ev_decode_loadSlot h3 (by omega)
      have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.loadSlot hrun d1 (by omega)) (by simp only [nonCallStepEvents, d1])
      rw [hfm base hbase hbase_def] at s1
      have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.loadSlot (st := { st with rdi := env base, pc := st.pc + 8 }) hrun d2 (by dsimp only; omega))
        (by simp only [nonCallStepEvents, d2])
      rw [hfm idx hidx hidx_def] at s2
      have s3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.loadSlot (st := { st with rdi := env base, rcx := env idx, pc := st.pc + 8 + 8 }) hrun d3 (by dsimp only; omega))
        (by simp only [nonCallStepEvents, d3])
      rw [hfm val hval hval_def] at s3
      have hb4 : hasBytesAt linkedImage (st.pc + 8 + 8 + 8) (storeCoreBytes sw) := by
        simpa [List.length_append, Nat.add_assoc] using h4
      have ex4 := ev_exec_storeCore (cfg := cfg) (callees := callees) (havoc := havoc)
        (st := { st with rdi := env base, rcx := env idx, rax := env val, pc := st.pc + 8 + 8 + 8 }) hrun hb4 hsafe.2
      have ex := ev_trans_nil_left
        (ev_step_nil s1 (ev_step_nil s2 (execStoreWorldLinkedWithEvents_single s3))) ex4
      refine ⟨4, 4, _, ex, Nat.le_refl _, Nat.le_refl _, hrun,
        by simp [hpc']; omega,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, hfm⟩
    · cases hv
  | storeBE rc sw base idx val =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc _ halloc _ hfm hsafe
    have ⟨hbase_def, hidx_def, hval_def, hdef_eq⟩ : base ∈ defInit ∧ idx ∈ defInit ∧ val ∈ defInit ∧ defInit' = defInit := by
      simp only [checkSWStmtDefInit] at hdef; split at hdef
      · rename_i hc; simp only [Bool.and_eq_true, List.contains_iff_mem] at hc
        injection hdef with heq; exact ⟨hc.1.1, hc.1.2, hc.2, heq.symm⟩
      · cases hdef
    cases hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨⟨hbase, hidx⟩, hval⟩
      rcases ev_cursorMatches_consumeAt hm hv with ⟨hb, _, hpc', _⟩
      have ⟨h123, h4⟩ := hasBytesAt_append.mp hb
      have ⟨h12, h3⟩ := hasBytesAt_append.mp h123
      have ⟨h1, h2⟩ := hasBytesAt_append.mp h12
      subst hpc
      have d1 := ev_decode_loadSlot h1 (by omega)
      have d2 : decodeStoreWorldAt linkedImage (st.pc + 8) = some (.base (.loadSlot .rcx (8 * idx)), 8) := by
        simpa using ev_decode_loadSlot h2 (by omega)
      have d3 : decodeStoreWorldAt linkedImage (st.pc + 8 + 8) = some (.base (.loadSlot .rax (8 * val)), 8) := by
        simpa [Nat.add_assoc] using ev_decode_loadSlot h3 (by omega)
      have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.loadSlot hrun d1 (by omega)) (by simp only [nonCallStepEvents, d1])
      rw [hfm base hbase hbase_def] at s1
      have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.loadSlot (st := { st with rdi := env base, pc := st.pc + 8 }) hrun d2 (by dsimp only; omega))
        (by simp only [nonCallStepEvents, d2])
      rw [hfm idx hidx hidx_def] at s2
      have s3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
        (.loadSlot (st := { st with rdi := env base, rcx := env idx, pc := st.pc + 8 + 8 }) hrun d3 (by dsimp only; omega))
        (by simp only [nonCallStepEvents, d3])
      rw [hfm val hval hval_def] at s3
      have hb4 : hasBytesAt linkedImage (st.pc + 8 + 8 + 8) (storeBECoreBytes sw) := by
        simpa [List.length_append, Nat.add_assoc] using h4
      have ex4 := ev_exec_storeBECore (cfg := cfg) (callees := callees) (havoc := havoc)
        (st := { st with rdi := env base, rcx := env idx, rax := env val, pc := st.pc + 8 + 8 + 8 }) hrun hb4 hsafe.2
      have ex := ev_trans_nil_left
        (ev_step_nil s1 (ev_step_nil s2 (execStoreWorldLinkedWithEvents_single s3))) ex4
      have hsteps_le : 3 + (storeBESteps sw - 3) ≤ storeBESteps sw := by cases sw <;> decide
      refine ⟨3 + (storeBESteps sw - 3), 3 + (storeBESteps sw - 3), _,
        ex, hsteps_le, hsteps_le, hrun,
        by simp [hpc']; omega,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        Nat.le_max_left _ _, rfl, hfm⟩
    · cases hv
  | call dst cIdx cHash args | callSW dst cIdx cHash args =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc halign halloc hstack hfm hsafe
    have ⟨hargs_def, hdef_eq⟩ : (∀ s ∈ args, s ∈ defInit) ∧ defInit' = addUniqueNat dst defInit := by
      simp only [checkSWStmtDefInit] at hdef; split at hdef
      · rename_i hc; injection hdef with heq
        exact ⟨fun s hs => List.contains_iff_mem.mp (List.all_eq_true.mp hc s hs), heq.symm⟩
      · cases hdef
    subst hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hda
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hda
      rcases hda with ⟨hdst, hargs_le⟩
      cases hget : linkTable[cIdx]? with
      | none => rw [hget] at hv; cases hv
      | some e =>
        rw [hget] at hv; dsimp only at hv; split at hv
        · rename_i hmeta
          simp only [Bool.and_eq_true, beq_iff_eq] at hmeta
          rcases hmeta with ⟨_, harity⟩
          cases ha : validateCallArgs numSlots callArgRegs args cur rest pc with
          | err => rw [ha] at hv; cases hv
          | ok c1 r1 p1 =>
            rw [ha] at hv; dsimp only at hv; split at hv
            · rename_i hp1_lt
              rcases ev_validateCallArgs_pc_cursor callArgRegs args cur c1 rest r1 pc p1 hm ha with ⟨hm1, _, _, _⟩
              rcases ev_cursorMatches_consumeAt hm1 hv with ⟨hb_cs, _, hpc', _⟩
              have ⟨hb_call, hb_st⟩ := hasBytesAt_append.mp hb_cs
              rcases ev_validateCallArgs_exec (cfg := cfg) (callees := callees) (havoc := havoc)
                hbound defInit args cur c1 rest r1 pc p1 env st hm ha hargs_def hrun hpc halloc hfm with
                ⟨a0, a1, a2, a3, ha0, ha1, ha2, ha3, exArgs⟩
              rcases hsafe with ⟨e', hget', hpre'⟩
              rw [hget] at hget'; injection hget' with heq; subst heq
              have hget_map := hget
              dsimp only [linkTable] at hget_map
              rw [List.getElem?_map] at hget_map
              cases hget_lc : callees[cIdx]? with
              | none => rw [hget_lc] at hget_map; cases hget_map
              | some lc =>
                rw [hget_lc] at hget_map
                simp only [Option.map_some, Option.some.injEq] at hget_map
                subst hget_map
                have hwf_e := linkTableWellFormed_entry hwf hget
                dsimp only [LinkedCallee.toLinkEntry] at harity hwf_e hpre' hstack
                have ha_ok := lc.contract.arity_ok a0 a1 a2 a3
                  (evalArgAt env args 0) (evalArgAt env args 1) (evalArgAt env args 2) (evalArgAt env args 3)
                  st.mem st.readable st.writable
                  (fun h => ha0 (by omega)) (fun h => ha1 (by omega))
                  (fun h => ha2 (by omega)) (fun h => ha3 (by omega))
                have hstep_ok := lc.contract.calleeStepBound_arity_ok a0 a1 a2 a3
                  (evalArgAt env args 0) (evalArgAt env args 1) (evalArgAt env args 2) (evalArgAt env args 3)
                  st.mem
                  (fun h => ha0 (by omega)) (fun h => ha1 (by omega))
                  (fun h => ha2 (by omega)) (fun h => ha3 (by omega))
                have hev_ok := hcfgArity cIdx lc.toLinkEntry hget a0 a1 a2 a3
                  (evalArgAt env args 0) (evalArgAt env args 1) (evalArgAt env args 2) (evalArgAt env args 3)
                  st.mem
                  (fun h => ha0 (by dsimp only [LinkedCallee.toLinkEntry] at h; omega))
                  (fun h => ha1 (by dsimp only [LinkedCallee.toLinkEntry] at h; omega))
                  (fun h => ha2 (by dsimp only [LinkedCallee.toLinkEntry] at h; omega))
                  (fun h => ha3 (by dsimp only [LinkedCallee.toLinkEntry] at h; omega))
                have hpre : lc.contract.precond a0 a1 a2 a3 st.mem st.readable st.writable := ha_ok.1.mpr hpre'
                let disp : Int := (lc.targetOff : Int) - ((p1 + 5 : Nat) : Int)
                have hdisp_int : (BitVec.ofInt 32 disp).toInt = disp :=
                  ev_ofInt32_toInt disp (by omega) (by omega)
                have htarget : (p1 + 5 : Int) + (BitVec.ofInt 32 disp).toInt = (lc.targetOff : Int) := by
                  rw [hdisp_int]; omega
                have hdec_call := ev_decode_callRel32 hb_call
                have hlim : st.stackDepth + 8 + lc.contract.calleeStackBytes ≤ st.stackLimit := by
                  simp only [swMaxCalleeCallStack, hget, LinkedCallee.toLinkEntry] at hstack; omega
                let stCall : CallLinkState := { st with rdi := a0, rsi := a1, rdx := a2, rcx := a3, pc := p1 }
                let cInit : MemAbiInitState :=
                  { rdi := a0, rsi := a1, rdx := a2, rcx := a3,
                    rax0 := st.rax, r8_0 := st.r8, r9_0 := st.r9, r10_0 := st.r10, r11_0 := st.r11,
                    rbx0 := st.rbx, rbp0 := st.rbp, r12_0 := st.r12, r13_0 := st.r13,
                    r14_0 := st.r14, r15_0 := st.r15, rsp0 := st.rsp - 8#64,
                    zf0 := some st.flags.zf, sf0 := some st.flags.sf,
                    of0 := some st.flags.of, cf0 := some st.flags.cf,
                    mem0 := st.mem, readable := st.readable, retAddr := BitVec.ofNat 64 (p1 + 5) }
                have halign_c : cInit.rsp0.toNat % 16 = 8 := by
                  have hsub : (st.rsp - 8#64).toNat = (2 ^ 64 - 8 + st.rsp.toNat) % 2 ^ 64 := BitVec.toNat_sub st.rsp 8#64
                  have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
                  simpa [cInit] using (by omega : ((2 ^ 64 - 8 + st.rsp.toNat) % 2 ^ 64) % 16 = 8)
                have hlc_mem : lc ∈ callees := List.mem_of_getElem? hget_lc
                rcases hres lc hlc_mem cInit st.writable halign_c hpre with
                  ⟨fuel, peakStack, cPost, hfuel_le, hpeak_le, hexec_c, hpeak_eq,
                   hrax_c, hmem_c, hrbx_c, hrbp_c, hr12_c, hr13_c, hr14_c, hr15_c, hrsp_c, hret_c⟩
                have hrsp_c' : cPost.rsp = st.rsp := by rw [hrsp_c]; exact BitVec.sub_add_cancel st.rsp 8#64
                have hmem_c' : cPost.mem = lc.contract.specMem a0 a1 a2 a3 st.mem := funext hmem_c
                have sCall := StepStoreWorldLinkedWithEvents.concreteCall
                  (cfg := cfg) (linkedImage := linkedImage) (callees := callees) (havoc := havoc)
                  (st := stCall) (disp := BitVec.ofInt 32 disp) (targetOff := lc.targetOff)
                  (calleeIdx := cIdx) (lc := lc) (fuel := fuel) (peakStack := peakStack) (cPost := cPost)
                  hrun hdec_call htarget hget_lc rfl (hcalleeBytes lc hlc_mem) halign hpeak_le hfuel_le hlim hpre
                  ⟨hexec_c, hpeak_eq, hrsp_c', hret_c⟩
                have dSt : decodeStoreWorldAt linkedImage (p1 + 5) = some (.base (.storeSlot .rax (8 * dst)), 8) := by
                  simpa [List.length_append] using ev_decode_storeSlot hb_st (by omega)
                have sSt := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                  (.storeSlot (st := { st with
                    rax := cPost.rax, mem := cPost.mem,
                    rbx := cPost.rbx, rbp := cPost.rbp,
                    r12 := cPost.r12, r13 := cPost.r13, r14 := cPost.r14, r15 := cPost.r15,
                    rcx := (havoc st.callCount).rcx, rdx := (havoc st.callCount).rdx,
                    rsi := (havoc st.callCount).rsi, rdi := (havoc st.callCount).rdi,
                    r8 := (havoc st.callCount).r8, r9 := (havoc st.callCount).r9,
                    r10 := (havoc st.callCount).r10, r11 := (havoc st.callCount).r11,
                    flags := (havoc st.callCount).flags,
                    maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + lc.contract.calleeStackBytes),
                    pc := p1 + 5, callCount := st.callCount + 1 }) hrun dSt (by dsimp only; omega))
                  (by simp only [nonCallStepEvents, dSt])
                have ex := ev_trans_nil_left exArgs
                  (ev_trans_nil_right (execStoreWorldLinkedWithEvents_single sCall) (execStoreWorldLinkedWithEvents_single sSt))
                rw [hev_ok] at ex
                simp only [evalStoreWorldStmtWithEvents, evalSWStmtStepBound, evalSWStmtInclusiveStepBound, hget, LinkedCallee.toLinkEntry]
                refine ⟨args.length + 2, args.length + (1 + fuel + 1), _, ex,
                  Nat.le_refl _, by dsimp only [cInit] at hfuel_le; rw [← hstep_ok]; omega, hrun,
                  by simp [hpc'],
                  rfl, hrbx_c, hrbp_c, hr12_c, hr13_c, hr14_c, hr15_c,
                  rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                  by simp [swMaxCalleeCallStack, hget, LinkedCallee.toLinkEntry, Nat.add_assoc],
                  by dsimp only; rw [hmem_c', ha_ok.2.2], ?_⟩
                dsimp only [getSlotReg]
                rw [hrax_c, ha_ok.2.1]
                exact ev_frameMatches_update hfm hdst hbound
            · cases hv
        · cases hv
    · cases hv
  | ifNz cond t e iht ihe =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc halign halloc hstack hfm hsafe
    have ⟨hcond_def, dT, dE, hdefT, hdefE, hdef_eq⟩ :
        cond ∈ defInit ∧ ∃ dT dE,
          checkSWStmtDefInit defInit t = some dT ∧
          checkSWStmtDefInit defInit e = some dE ∧
          defInit' = listInterNat dT dE := by
      simp only [checkSWStmtDefInit] at hdef; split at hdef
      · rename_i hc
        cases ht : checkSWStmtDefInit defInit t with
        | none => rw [ht] at hdef; cases hdef
        | some dT =>
          cases he : checkSWStmtDefInit defInit e with
          | none => rw [ht, he] at hdef; cases hdef
          | some dE =>
            rw [ht, he] at hdef; injection hdef with heq
            exact ⟨List.contains_iff_mem.mp hc, dT, dE, rfl, rfl, heq.symm⟩
      · cases hdef
    subst hdef_eq
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hcond
      dsimp only at hv; split at hv
      · rename_i hlens
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hlens
        rcases hlens with ⟨htLen_lt, heLen_lt⟩
        cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at hv; cases hv
        | ok c1 r1 p1 =>
          rw [h1] at hv; dsimp only at hv
          rcases ev_cursorMatches_consumeAt hm h1 with ⟨hb1, hm1, hp1, _⟩
          cases h2 : validateStoreWorldStmt numSlots linkTable t c1 r1 p1 with
          | err => rw [h2] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h2] at hv; dsimp only at hv; split at hv
            · rename_i hp2_eq
              have hp2_nat : p2 = p1 + swStmtByteLen t := eq_of_beq hp2_eq
              rcases ev_validateStoreWorldStmt_pc_cursor t c1 c2 r1 r2 p1 p2 hm1 h2 with ⟨hm2, _⟩
              cases h3 : consumeBytesAt _ c2 r2 p2 with
              | err => rw [h3] at hv; cases hv
              | ok c3 r3 p3 =>
                rw [h3] at hv; dsimp only at hv
                rcases ev_cursorMatches_consumeAt hm2 h3 with ⟨hb3, hm3, hp3, _⟩
                cases h4 : validateStoreWorldStmt numSlots linkTable e c3 r3 p3 with
                | err => rw [h4] at hv; cases hv
                | ok c4 r4 p4 =>
                  rw [h4] at hv; dsimp only at hv; split at hv
                  · rename_i hp4_eq
                    injection hv with hc hr hp; subst hc; subst hr; subst hp
                    have hp4_nat : p4 = p3 + swStmtByteLen e := eq_of_beq hp4_eq
                    have ⟨hb1a, hb1bc⟩ := hasBytesAt_append.mp (show hasBytesAt linkedImage pc
                      (loadSlotBytes .rax cond ++ ([0x48, 0x85, 0xc0] ++ ([0x0f, 0x84] ++ i32le (swStmtByteLen t + 5 : Nat)))) from by simpa [List.append_assoc] using hb1)
                    have ⟨hb1b, hb1c⟩ := hasBytesAt_append.mp hb1bc
                    subst hpc
                    have d1 := ev_decode_loadSlot hb1a (by omega)
                    have s1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                      (.loadSlot hrun d1 (by omega)) (by simp only [nonCallStepEvents, d1])
                    rw [hfm cond hcond hcond_def] at s1
                    have d2 : decodeStoreWorldAt linkedImage (st.pc + 8) = some (.base .testRaxRax, 3) := by
                      unfold decodeStoreWorldAt; rw [show st.pc + 8 = st.pc + (loadSlotBytes .rax cond).length from rfl, hb1b]; rfl
                    have s2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                      (.testRaxRax (st := { st with rax := env cond, pc := st.pc + 8 }) hrun d2)
                      (by simp only [nonCallStepEvents, d2])
                    have d3 : decodeStoreWorldAt linkedImage (st.pc + 8 + 3) =
                        some (.base (.jeRel32 (BitVec.ofInt 32 ((swStmtByteLen t + 5 : Nat) : Int))), 6) := by
                      simpa [List.length_append, Nat.add_assoc] using ev_decode_jeRel32 hb1c
                    have hp1_eq : p1 = st.pc + 17 := by simpa [List.length_append] using hp1
                    have hp3_eq : p3 = p2 + 5 := by simpa [List.length_append] using hp3
                    have hdispT : (BitVec.ofInt 32 ((swStmtByteLen t + 5 : Nat) : Int)).toInt = ((swStmtByteLen t + 5 : Nat) : Int) :=
                      ev_ofInt32_toInt _ (by omega) (by omega)
                    have hdispE : (BitVec.ofInt 32 ((swStmtByteLen e : Nat) : Int)).toInt = ((swStmtByteLen e : Nat) : Int) :=
                      ev_ofInt32_toInt _ (by omega) (by omega)
                    have hstkT : st.stackDepth + swMaxCalleeCallStack linkTable t ≤ st.stackLimit := by
                      have := ev_le_nat_max_left (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e)
                      simp only [swMaxCalleeCallStack] at hstack; omega
                    have hstkE : st.stackDepth + swMaxCalleeCallStack linkTable e ≤ st.stackLimit := by
                      have := ev_le_nat_max_right (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e)
                      simp only [swMaxCalleeCallStack] at hstack; omega
                    by_cases hnz : (env cond != 0#64) = true
                    · have hzf : (env cond == 0#64) = false := by cases hq : (env cond == 0#64) <;> simp_all [bne]
                      have s3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                        (.jeRel32 (st := { st with rax := env cond, flags := { zf := env cond == 0#64, sf := (env cond).msb, of := false, cf := false }, pc := st.pc + 8 + 3 })
                          hrun d3 (nextPc := p1) (by simp [hzf, hp1_eq]; omega))
                        (by simp only [nonCallStepEvents, d3])
                      have hsafeT : SWStmtSafe linkTable st.readable st.writable t env { mem := st.mem } := by
                        simpa [SWStmtSafe, hnz] using hsafe
                      rcases iht defInit dT c1 c2 r1 r2 p1 p2 hdefT hm1 h2 havoc env
                          { st with rax := env cond, flags := { zf := env cond == 0#64, sf := (env cond).msb, of := false, cf := false }, pc := p1 }
                          hrun rfl halign halloc hstkT hfm hsafeT with
                        ⟨stT, totT, postT, exT, hstepsT, htotT, hrunT, hpcT, hrspT, hrbxT, hrbpT, hr12T, hr13T, hr14T, hr15T,
                         hrsp0T, hdepT, halT, hlimT, hsavT, hradT, hwrtT, hretT, hmaxT, hmemT, hfmT⟩
                      have dJmp := ev_decode_jmpRel32 hb3
                      have dJmp' : decodeStoreWorldAt linkedImage postT.pc = some (.base (.jmpRel32 (BitVec.ofInt 32 ((swStmtByteLen e : Nat) : Int))), 5) := by
                        rw [hpcT]; exact dJmp
                      have sJmp := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                        (.jmpRel32 (st := postT) hrunT dJmp'
                          (nextPc := p4) (by rw [hpcT, hdispE, hp4_nat, hp3_eq]; omega))
                        (by simp only [nonCallStepEvents, dJmp'])
                      have ex := ev_trans_nil_left
                        (ev_step_nil s1 (ev_step_nil s2 (execStoreWorldLinkedWithEvents_single s3)))
                        (ev_trans_nil_right exT (execStoreWorldLinkedWithEvents_single sJmp))
                      simp only [evalStoreWorldStmtWithEvents, evalSWStmtStepBound, evalSWStmtInclusiveStepBound, hnz, ↓reduceIte]
                      refine ⟨3 + (stT + 1), 3 + (totT + 1), _, ex, ?_, ?_, hrunT, rfl, hrspT, hrbxT, hrbpT,
                        hr12T, hr13T, hr14T, hr15T, hrsp0T, hdepT, halT, hlimT, hsavT, hradT, hwrtT, hretT,
                        ?_, hmemT, ev_frameMatches_mono (fun s hs => (mem_listInterNat.mp hs).1) hfmT⟩
                      · dsimp only at hstepsT; omega
                      · dsimp only at htotT; omega
                      · have h1 := ev_le_nat_max_left (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e)
                        have h2 := ev_le_nat_max_left st.maxStackUsed (st.stackDepth + Nat.max (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e))
                        have h3 := ev_le_nat_max_right st.maxStackUsed (st.stackDepth + Nat.max (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e))
                        simp only [swMaxCalleeCallStack]; dsimp only at hmaxT
                        exact Nat.le_trans hmaxT (ev_nat_max_le h2 (by omega))
                    · have hnzF : (env cond != 0#64) = false := Bool.eq_false_iff.mpr hnz
                      have hzf : (env cond == 0#64) = true := by cases hq : (env cond == 0#64) <;> simp_all [bne]
                      have s3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                        (.jeRel32 (st := { st with rax := env cond, flags := { zf := env cond == 0#64, sf := (env cond).msb, of := false, cf := false }, pc := st.pc + 8 + 3 })
                          hrun d3 (nextPc := p3) (by dsimp only; simp only [hzf, ↓reduceIte]; rw [hdispT]; omega))
                        (by simp only [nonCallStepEvents, d3])
                      have hsafeE : SWStmtSafe linkTable st.readable st.writable e env { mem := st.mem } := by
                        simpa [SWStmtSafe, hnzF] using hsafe
                      rcases ihe defInit dE c3 c4 r3 r4 p3 p4 hdefE hm3 h4 havoc env
                          { st with rax := env cond, flags := { zf := env cond == 0#64, sf := (env cond).msb, of := false, cf := false }, pc := p3 }
                          hrun rfl halign halloc hstkE hfm hsafeE with
                        ⟨stE, totE, postE, exE, hstepsE, htotE, hrunE, hpcE, hrspE, hrbxE, hrbpE, hr12E, hr13E, hr14E, hr15E,
                         hrsp0E, hdepE, halE, hlimE, hsavE, hradE, hwrtE, hretE, hmaxE, hmemE, hfmE⟩
                      have ex := ev_trans_nil_left
                        (ev_step_nil s1 (ev_step_nil s2 (execStoreWorldLinkedWithEvents_single s3))) exE
                      simp only [evalStoreWorldStmtWithEvents, evalSWStmtStepBound, evalSWStmtInclusiveStepBound, hnzF, Bool.false_eq_true, ↓reduceIte]
                      refine ⟨3 + stE, 3 + totE, _, ex, ?_, ?_, hrunE, hpcE, hrspE, hrbxE, hrbpE,
                        hr12E, hr13E, hr14E, hr15E, hrsp0E, hdepE, halE, hlimE, hsavE, hradE, hwrtE, hretE,
                        ?_, hmemE, ev_frameMatches_mono (fun s hs => (mem_listInterNat.mp hs).2) hfmE⟩
                      · dsimp only at hstepsE; omega
                      · dsimp only at htotE; omega
                      · have h1 := ev_le_nat_max_right (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e)
                        have h2 := ev_le_nat_max_left st.maxStackUsed (st.stackDepth + Nat.max (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e))
                        have h3 := ev_le_nat_max_right st.maxStackUsed (st.stackDepth + Nat.max (swMaxCalleeCallStack linkTable t) (swMaxCalleeCallStack linkTable e))
                        simp only [swMaxCalleeCallStack]; dsimp only at hmaxE
                        exact Nat.le_trans hmaxE (ev_nat_max_le h2 (by omega))
                  · cases hv
            · cases hv
      · cases hv
    · cases hv
  | forLoop countSlot iterSlot body ihb =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc halign halloc hstack hfm hsafe
    have ⟨hcnt_def, dBody, hdefBody, hdef_eq⟩ :
        countSlot ∈ defInit ∧ ∃ dBody,
          checkSWStmtDefInit (addUniqueNat iterSlot defInit) body = some dBody ∧
          defInit' = defInit := by
      simp only [checkSWStmtDefInit] at hdef; split at hdef
      · rename_i hc
        cases hb : checkSWStmtDefInit (addUniqueNat iterSlot defInit) body with
        | none => rw [hb] at hdef; cases hdef
        | some dB =>
          rw [hb] at hdef; injection hdef with heq
          exact ⟨List.contains_iff_mem.mp hc, dB, rfl, heq.symm⟩
      · cases hdef
    cases hdef_eq
    have hiter_in : iterSlot ∈ addUniqueNat iterSlot defInit := mem_addUniqueNat.mpr (Or.inl rfl)
    have hcnt_in : countSlot ∈ addUniqueNat iterSlot defInit := mem_addUniqueNat.mpr (Or.inr hcnt_def)
    unfold validateStoreWorldStmt at hv; split at hv
    · rename_i hmeta
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hmeta
      rcases hmeta with ⟨⟨⟨⟨hcnt, hiter⟩, hne_ci⟩, hnw_cnt⟩, hnw_iter⟩
      dsimp only at hv; split at hv
      · rename_i hblen_lt
        cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at hv; cases hv
        | ok c1 r1 p1 =>
          rw [h1] at hv; dsimp only at hv
          rcases ev_cursorMatches_consumeAt hm h1 with ⟨hb1, hm1, hp1, _⟩
          cases h2 : validateStoreWorldStmt numSlots linkTable body c1 r1 p1 with
          | err => rw [h2] at hv; cases hv
          | ok c2 r2 p2 =>
            rw [h2] at hv; dsimp only at hv; split at hv
            · rename_i hp2_eq
              have hp2_nat : p2 = p1 + swStmtByteLen body := eq_of_beq hp2_eq
              rcases ev_validateStoreWorldStmt_pc_cursor body c1 c2 r1 r2 p1 p2 hm1 h2 with ⟨hm2, _⟩
              rcases ev_cursorMatches_consumeAt hm2 hv with ⟨hb3, _, hp3, _⟩
              have ⟨h_xor, h_hdr1⟩ := hasBytesAt_append.mp (show hasBytesAt linkedImage pc
                ([0x31, 0xc0] ++ (storeSlotBytes .rax iterSlot ++ (loadSlotBytes .rax iterSlot ++
                  (loadSlotBytes .rcx countSlot ++ ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x83] ++ i32le (swStmtByteLen body + 24 : Nat))))))) from by simpa [List.append_assoc] using hb1)
              have ⟨h_st0, h_hdr2⟩ := hasBytesAt_append.mp h_hdr1
              have ⟨h_ldi, h_hdr3⟩ := hasBytesAt_append.mp h_hdr2
              have ⟨h_ldc, h_hdr4⟩ := hasBytesAt_append.mp h_hdr3
              have ⟨h_cmp, h_jae⟩ := hasBytesAt_append.mp h_hdr4
              have ⟨h_l1, h_lat1⟩ := hasBytesAt_append.mp (show hasBytesAt linkedImage p2
                (loadSlotBytes .rax iterSlot ++ ([0x48, 0xff, 0xc0] ++ (storeSlotBytes .rax iterSlot ++
                  ([0xe9] ++ i32le (-((swStmtByteLen body + 49 : Nat) : Int)))))) from by simpa [List.append_assoc] using hb3)
              have ⟨h_inc, h_lat2⟩ := hasBytesAt_append.mp h_lat1
              have ⟨h_l2, h_jmp⟩ := hasBytesAt_append.mp h_lat2
              have hp1_eq : p1 = pc + 35 := by simpa [List.length_append] using hp1
              have hp3_eq : pc' = p2 + 24 := by simpa [List.length_append] using hp3
              have hdispExit : (BitVec.ofInt 32 ((swStmtByteLen body + 24 : Nat) : Int)).toInt = ((swStmtByteLen body + 24 : Nat) : Int) :=
                ev_ofInt32_toInt _ (by omega) (by omega)
              have hdispBack : (BitVec.ofInt 32 (-((swStmtByteLen body + 49 : Nat) : Int))).toInt = -((swStmtByteLen body + 49 : Nat) : Int) :=
                ev_ofInt32_toInt _ (by omega) (by omega)
              let stepEval := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
                let (e1, w1) := evalStoreWorldStmt linkTable body e w0
                (updateSlot e1 iterSlot (i + 1#64), w1)
              let stepEvalEv := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
                let (e1, w1, ev1) := evalStoreWorldStmtWithEvents cfg linkTable body e w0
                (updateSlot e1 iterSlot (i + 1#64), w1, ev1)
              let stepSafe := fun (_ : BitVec 64) (e : SlotEnv) (w0 : World) =>
                SWStmtSafe linkTable st.readable st.writable body e w0
              have hloop : ∀ (k base : Nat) (eCur : SlotEnv) (sCur : CallLinkState),
                  base + k = (env countSlot).toNat →
                  (env countSlot).toNat < 2 ^ 62 →
                  eCur countSlot = env countSlot →
                  eCur iterSlot = BitVec.ofNat 64 base →
                  sCur.halted = false →
                  sCur.pc = pc + 10 →
                  sCur.rsp = st.rsp →
                  sCur.rbx = st.rbx → sCur.rbp = st.rbp →
                  sCur.r12 = st.r12 → sCur.r13 = st.r13 → sCur.r14 = st.r14 → sCur.r15 = st.r15 →
                  sCur.rsp0 = st.rsp0 → sCur.stackDepth = st.stackDepth →
                  sCur.stackAlloc = st.stackAlloc → sCur.stackLimit = st.stackLimit →
                  sCur.savedRbx = st.savedRbx → sCur.readable = st.readable →
                  sCur.writable = st.writable → sCur.retPc = st.retPc →
                  sCur.maxStackUsed ≤ Nat.max st.maxStackUsed (st.stackDepth + swMaxCalleeCallStack linkTable body) →
                  FrameMatches numSlots (addUniqueNat iterSlot defInit) sCur.rsp sCur.stackMem eCur →
                  SWForIterSafe stepEval stepSafe base k eCur { mem := sCur.mem } →
                  let resL := evalSWForIterWithEvents stepEvalEv base k eCur { mem := sCur.mem }
                  ∃ (steps totalSteps : Nat) (sFin : CallLinkState),
                    ExecStoreWorldLinkedWithEvents cfg linkedImage callees havoc steps totalSteps resL.2.2 sCur sFin ∧
                    steps ≤ evalSWForStepBound linkTable iterSlot body (evalSWStmtStepBound linkTable body) base k eCur { mem := sCur.mem } ∧
                    totalSteps ≤ evalSWForStepBound linkTable iterSlot body (evalSWStmtInclusiveStepBound linkTable body) base k eCur { mem := sCur.mem } ∧
                    sFin.halted = false ∧ sFin.pc = pc' ∧
                    sFin.rsp = st.rsp ∧
                    sFin.rbx = st.rbx ∧ sFin.rbp = st.rbp ∧
                    sFin.r12 = st.r12 ∧ sFin.r13 = st.r13 ∧ sFin.r14 = st.r14 ∧ sFin.r15 = st.r15 ∧
                    sFin.rsp0 = st.rsp0 ∧ sFin.stackDepth = st.stackDepth ∧
                    sFin.stackAlloc = st.stackAlloc ∧ sFin.stackLimit = st.stackLimit ∧
                    sFin.savedRbx = st.savedRbx ∧ sFin.readable = st.readable ∧
                    sFin.writable = st.writable ∧ sFin.retPc = st.retPc ∧
                    sFin.maxStackUsed ≤ Nat.max st.maxStackUsed (st.stackDepth + swMaxCalleeCallStack linkTable body) ∧
                    sFin.mem = resL.2.1.mem ∧
                    FrameMatches numSlots defInit sFin.rsp sFin.stackMem resL.1 := by
                intro k
                induction k with
                | zero =>
                  intro base eCur sCur hbk hlt hcntEq hiterEq hrunC hpcC hrspC hrbxC hrbpC
                    hr12C hr13C hr14C hr15C hrsp0C hdepC halC hlimC hsavC hradC hwrtC hretC hmaxC hfmC _
                  have hldi : decodeStoreWorldAt linkedImage (pc + 10) = some (.base (.loadSlot .rax (8 * iterSlot)), 8) := by
                    simpa [List.length_append, Nat.add_assoc] using ev_decode_loadSlot h_ldi (by omega)
                  have hldc : decodeStoreWorldAt linkedImage (pc + 10 + 8) = some (.base (.loadSlot .rcx (8 * countSlot)), 8) := by
                    simpa [List.length_append, Nat.add_assoc] using ev_decode_loadSlot h_ldc (by omega)
                  have hcmp : decodeStoreWorldAt linkedImage (pc + 10 + 8 + 8) = some (.base .cmpRaxRcx, 3) := by
                    unfold decodeStoreWorldAt
                    have h_cmp' : hasBytesAt linkedImage (pc + 10 + 8 + 8) [0x48, 0x39, 0xc8] := by simpa [List.length_append, Nat.add_assoc] using h_cmp
                    rw [h_cmp']; rfl
                  have hjae : decodeStoreWorldAt linkedImage (pc + 10 + 8 + 8 + 3) =
                      some (.base (.jaeRel32 (BitVec.ofInt 32 ((swStmtByteLen body + 24 : Nat) : Int))), 6) := by
                    simpa [List.length_append, Nat.add_assoc] using ev_decode_jaeRel32 h_jae
                  have sc1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                    (.loadSlot (st := sCur) hrunC (by rw [hpcC]; exact hldi) (by omega))
                    (by simp only [nonCallStepEvents, hpcC, hldi])
                  rw [hfmC iterSlot hiter hiter_in, hiterEq] at sc1
                  have sc2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                    (.loadSlot (st := { sCur with rax := BitVec.ofNat 64 base, pc := pc + 10 + 8 }) hrunC hldc (by dsimp only; omega))
                    (by simp only [nonCallStepEvents, hldc])
                  rw [hfmC countSlot hcnt hcnt_in, hcntEq] at sc2
                  have sc3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                    (.cmpRaxRcx (st := { sCur with rax := BitVec.ofNat 64 base, rcx := env countSlot, pc := pc + 10 + 8 + 8 }) hrunC hcmp)
                    (by simp only [nonCallStepEvents, hcmp])
                  have hcfF : (cmpFlags64 (BitVec.ofNat 64 base) (env countSlot)).cf = false := by
                    simp only [cmpFlags64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)]
                    exact decide_eq_false (by omega)
                  have sc4 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                    (.jaeRel32 (st := { sCur with rax := BitVec.ofNat 64 base, rcx := env countSlot, flags := cmpFlags64 (BitVec.ofNat 64 base) (env countSlot), pc := pc + 10 + 8 + 8 + 3 }) hrunC hjae
                      (nextPc := pc') (by dsimp only; simp only [hcfF, Bool.not_false, ↓reduceIte]; rw [hdispExit]; omega))
                    (by simp only [nonCallStepEvents, hjae])
                  rw [hpcC] at sc1
                  exact ⟨4, 4, _, ev_step_nil sc1 (ev_step_nil sc2 (ev_step_nil sc3 (execStoreWorldLinkedWithEvents_single sc4))),
                    Nat.le_refl _, Nat.le_refl _,
                    hrunC, rfl, hrspC, hrbxC, hrbpC, hr12C, hr13C, hr14C, hr15C, hrsp0C, hdepC,
                    halC, hlimC, hsavC, hradC, hwrtC, hretC, hmaxC, rfl,
                    ev_frameMatches_mono (fun s hs => mem_addUniqueNat.mpr (Or.inr hs)) hfmC⟩
                | succ k' ihk =>
                  intro base eCur sCur hbk hlt hcntEq hiterEq hrunC hpcC hrspC hrbxC hrbpC
                    hr12C hr13C hr14C hr15C hrsp0C hdepC halC hlimC hsavC hradC hwrtC hretC hmaxC hfmC hsafeL
                  rcases hsafeL with ⟨hsBody, hsRest⟩
                  have hldi : decodeStoreWorldAt linkedImage (pc + 10) = some (.base (.loadSlot .rax (8 * iterSlot)), 8) := by
                    simpa [List.length_append, Nat.add_assoc] using ev_decode_loadSlot h_ldi (by omega)
                  have hldc : decodeStoreWorldAt linkedImage (pc + 10 + 8) = some (.base (.loadSlot .rcx (8 * countSlot)), 8) := by
                    simpa [List.length_append, Nat.add_assoc] using ev_decode_loadSlot h_ldc (by omega)
                  have hcmp : decodeStoreWorldAt linkedImage (pc + 10 + 8 + 8) = some (.base .cmpRaxRcx, 3) := by
                    unfold decodeStoreWorldAt
                    have h_cmp' : hasBytesAt linkedImage (pc + 10 + 8 + 8) [0x48, 0x39, 0xc8] := by simpa [List.length_append, Nat.add_assoc] using h_cmp
                    rw [h_cmp']; rfl
                  have hjae : decodeStoreWorldAt linkedImage (pc + 10 + 8 + 8 + 3) =
                      some (.base (.jaeRel32 (BitVec.ofInt 32 ((swStmtByteLen body + 24 : Nat) : Int))), 6) := by
                    simpa [List.length_append, Nat.add_assoc] using ev_decode_jaeRel32 h_jae
                  have sc1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                    (.loadSlot (st := sCur) hrunC (by rw [hpcC]; exact hldi) (by omega))
                    (by simp only [nonCallStepEvents, hpcC, hldi])
                  rw [hfmC iterSlot hiter hiter_in, hiterEq] at sc1
                  have sc2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                    (.loadSlot (st := { sCur with rax := BitVec.ofNat 64 base, pc := pc + 10 + 8 }) hrunC hldc (by dsimp only; omega))
                    (by simp only [nonCallStepEvents, hldc])
                  rw [hfmC countSlot hcnt hcnt_in, hcntEq] at sc2
                  have sc3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                    (.cmpRaxRcx (st := { sCur with rax := BitVec.ofNat 64 base, rcx := env countSlot, pc := pc + 10 + 8 + 8 }) hrunC hcmp)
                    (by simp only [nonCallStepEvents, hcmp])
                  have hcfT : (cmpFlags64 (BitVec.ofNat 64 base) (env countSlot)).cf = true := by
                    simp only [cmpFlags64, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)]
                    exact decide_eq_true (by omega)
                  have sc4 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                    (.jaeRel32 (st := { sCur with rax := BitVec.ofNat 64 base, rcx := env countSlot, flags := cmpFlags64 (BitVec.ofNat 64 base) (env countSlot), pc := pc + 10 + 8 + 8 + 3 }) hrunC hjae
                      (nextPc := p1) (by simp only [hcfT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; omega))
                    (by simp only [nonCallStepEvents, hjae])
                  rw [hpcC] at sc1
                  have hstkB : sCur.stackDepth + swMaxCalleeCallStack linkTable body ≤ sCur.stackLimit := by
                    rw [hdepC, hlimC]; simpa [swMaxCalleeCallStack] using hstack
                  have hsafeB' : SWStmtSafe linkTable sCur.readable sCur.writable body eCur { mem := sCur.mem } := by
                    rw [hradC, hwrtC]; exact hsBody
                  rcases ihb (addUniqueNat iterSlot defInit) dBody c1 c2 r1 r2 p1 p2 hdefBody hm1 h2 havoc eCur
                      { sCur with rax := BitVec.ofNat 64 base, rcx := env countSlot, flags := cmpFlags64 (BitVec.ofNat 64 base) (env countSlot), pc := p1 }
                      hrunC rfl (by rw [hrspC]; exact halign)
                      (by rw [halC]; exact halloc) hstkB hfmC hsafeB' with
                    ⟨stB, totB, postB, exB, hstepsB, htotB, hrunB, hpcB, hrspB, hrbxB, hrbpB, hr12B, hr13B, hr14B, hr15B,
                     hrsp0B, hdepB, halB, hlimB, hsavB, hradB, hwrtB, hretB, hmaxB, hmemB, hfmB⟩
                  have hBodyErase := evalStoreWorldStmtWithEvents_erases cfg linkTable body eCur { mem := sCur.mem }
                  have hBody1 : (evalStoreWorldStmtWithEvents cfg linkTable body eCur { mem := sCur.mem }).1 =
                      (evalStoreWorldStmt linkTable body eCur { mem := sCur.mem }).1 := congrArg Prod.fst hBodyErase
                  have hBody2 : (evalStoreWorldStmtWithEvents cfg linkTable body eCur { mem := sCur.mem }).2.1 =
                      (evalStoreWorldStmt linkTable body eCur { mem := sCur.mem }).2 := congrArg Prod.snd hBodyErase
                  have hl1 := ev_decode_loadSlot h_l1 (by omega)
                  have hinc : decodeStoreWorldAt linkedImage (p2 + 8) = some (.base .incRax, 3) := by
                    unfold decodeStoreWorldAt; rw [show p2 + 8 = p2 + (loadSlotBytes .rax iterSlot).length from rfl, h_inc]; rfl
                  have hl2 : decodeStoreWorldAt linkedImage (p2 + 8 + 3) = some (.base (.storeSlot .rax (8 * iterSlot)), 8) := by
                    simpa [List.length_append, Nat.add_assoc] using ev_decode_storeSlot h_l2 (by omega)
                  have hjmp : decodeStoreWorldAt linkedImage (p2 + 8 + 3 + 8) =
                      some (.base (.jmpRel32 (BitVec.ofInt 32 (-((swStmtByteLen body + 49 : Nat) : Int)))), 5) := by
                    simpa [List.length_append, Nat.add_assoc] using ev_decode_jmpRel32 h_jmp
                  have hiterPres : (evalStoreWorldStmtWithEvents cfg linkTable body eCur { mem := sCur.mem }).1 iterSlot = BitVec.ofNat 64 base := by
                    rw [hBody1, evalStoreWorldStmt_preserves_unwritten linkTable body iterSlot hnw_iter eCur _, hiterEq]
                  have hcntPres : (evalStoreWorldStmtWithEvents cfg linkTable body eCur { mem := sCur.mem }).1 countSlot = env countSlot := by
                    rw [hBody1, evalStoreWorldStmt_preserves_unwritten linkTable body countSlot hnw_cnt eCur _, hcntEq]
                  have halPB : 8 * iterSlot + 8 ≤ postB.stackAlloc := by rw [halB, halC]; omega
                  have sl1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                    (.loadSlot (st := postB) hrunB (by rw [hpcB]; exact hl1) halPB)
                    (by simp only [nonCallStepEvents, hpcB, hl1])
                  rw [hfmB iterSlot hiter (ev_checkSWStmtDefInit_mono hdefBody iterSlot hiter_in), hiterPres] at sl1
                  let sL1 : CallLinkState := { postB with rax := BitVec.ofNat 64 base, pc := postB.pc + 8 }
                  have sl2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                    (.incRax (st := sL1) hrunB (by dsimp only [sL1]; rw [hpcB]; exact hinc))
                    (by simp only [nonCallStepEvents, sL1, hpcB, hinc])
                  let sL2 : CallLinkState := { sL1 with rax := BitVec.ofNat 64 base + 1#64, pc := sL1.pc + 3 }
                  have sl3 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                    (.storeSlot (st := sL2) hrunB (by dsimp only [sL2, sL1]; rw [hpcB]; exact hl2) halPB)
                    (by simp only [nonCallStepEvents, sL2, sL1, hpcB, hl2])
                  let sL3 : CallLinkState := { sL2 with stackMem := writeU64 postB.stackMem (postB.rsp + BitVec.ofNat 64 (8 * iterSlot)) (BitVec.ofNat 64 base + 1#64), pc := sL2.pc + 8 }
                  have sl4 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                    (.jmpRel32 (st := sL3) hrunB (by dsimp only [sL3, sL2, sL1]; rw [hpcB]; exact hjmp)
                      (nextPc := pc + 10) (by dsimp only [sL3, sL2, sL1]; rw [hpcB, hdispBack, hp2_nat, hp1_eq]; omega))
                    (by simp only [nonCallStepEvents, sL3, sL2, sL1, hpcB, hjmp])
                  let sL4 : CallLinkState := { sL3 with pc := pc + 10 }
                  let eNext := updateSlot (evalStoreWorldStmtWithEvents cfg linkTable body eCur { mem := sCur.mem }).1 iterSlot (BitVec.ofNat 64 base + 1#64)
                  have hfmNext : FrameMatches numSlots (addUniqueNat iterSlot defInit) sL4.rsp sL4.stackMem eNext :=
                    ev_frameMatches_mono
                      (fun s hs => mem_addUniqueNat.mpr (Or.inr (ev_checkSWStmtDefInit_mono hdefBody s hs)))
                      (ev_frameMatches_update hfmB hiter hbound)
                  have hiterNext : eNext iterSlot = BitVec.ofNat 64 (base + 1) := by
                    simp [eNext, updateSlot, BitVec.ofNat_add]
                  have hcntNext : eNext countSlot = env countSlot := by
                    simp [eNext, updateSlot, beq_false_of_ne hne_ci, hcntPres]
                  have hmaxNext : sL4.maxStackUsed ≤ Nat.max st.maxStackUsed (st.stackDepth + swMaxCalleeCallStack linkTable body) := by
                    dsimp only [sL4, sL3, sL2, sL1]
                    rw [hdepC] at hmaxB
                    exact Nat.le_trans hmaxB (ev_nat_max_le hmaxC (ev_le_nat_max_right _ _))
                  have hweqEv : ({ mem := sL4.mem } : World) = (evalStoreWorldStmtWithEvents cfg linkTable body eCur { mem := sCur.mem }).2.1 := by
                    dsimp only [sL4, sL3, sL2, sL1]
                    cases h : (evalStoreWorldStmtWithEvents cfg linkTable body eCur { mem := sCur.mem }).2.1
                    simp only [h] at hmemB; simp [hmemB]
                  have hweqBase : ({ mem := sL4.mem } : World) = (evalStoreWorldStmt linkTable body eCur { mem := sCur.mem }).2 :=
                    hweqEv.trans hBody2
                  have hsafeRest' : SWForIterSafe stepEval stepSafe (base + 1) k' eNext { mem := sL4.mem } := by
                    simpa [stepEval, eNext, hBody1, hweqBase] using hsRest
                  rcases ihk (base + 1) eNext sL4 (by omega) hlt hcntNext hiterNext hrunB rfl
                    (hrspB.trans hrspC) (hrbxB.trans hrbxC) (hrbpB.trans hrbpC)
                    (hr12B.trans hr12C) (hr13B.trans hr13C) (hr14B.trans hr14C) (hr15B.trans hr15C)
                    (hrsp0B.trans hrsp0C) (hdepB.trans hdepC) (halB.trans halC) (hlimB.trans hlimC)
                    (hsavB.trans hsavC) (hradB.trans hradC) (hwrtB.trans hwrtC) (hretB.trans hretC)
                    hmaxNext hfmNext hsafeRest' with
                    ⟨stRest, totRest, sFin, exRest, hstepsRest, htotRest, hrunF, hpcF, hrspF, hrbxF, hrbpF,
                     hr12F, hr13F, hr14F, hr15F, hrsp0F, hdepF, halF, hlimF, hsavF, hradF, hwrtF, hretF,
                     hmaxF, hmemF, hfmF⟩
                  have exAll := ev_trans_nil_left
                    (ev_step_nil sc1 (ev_step_nil sc2 (ev_step_nil sc3 (execStoreWorldLinkedWithEvents_single sc4))))
                    (execStoreWorldLinkedWithEvents_trans exB
                      (ev_trans_nil_left
                        (ev_step_nil sl1 (ev_step_nil sl2 (ev_step_nil sl3 (execStoreWorldLinkedWithEvents_single sl4))))
                        exRest))
                  simp only [evalSWForIterWithEvents, evalSWForStepBound, stepEvalEv]
                  refine ⟨4 + (stB + (4 + stRest)), 4 + (totB + (4 + totRest)), sFin, ?_, ?_, ?_, hrunF, hpcF, hrspF, hrbxF, hrbpF,
                    hr12F, hr13F, hr14F, hr15F, hrsp0F, hdepF, halF, hlimF, hsavF, hradF, hwrtF, hretF,
                    hmaxF, ?_, ?_⟩
                  · rw [hweqEv] at exAll; exact exAll
                  · dsimp only at hstepsB; dsimp only [eNext] at hstepsRest; rw [hBody1, hweqBase] at hstepsRest; omega
                  · dsimp only at htotB; dsimp only [eNext] at htotRest; rw [hBody1, hweqBase] at htotRest; omega
                  · rw [hweqEv] at hmemF; simpa [stepEvalEv, eNext] using hmemF
                  · rw [hweqEv] at hfmF; simpa [stepEvalEv, eNext] using hfmF
              subst hpc
              have dxor : decodeStoreWorldAt linkedImage st.pc = some (.base .xorEaxEax, 2) := by
                unfold decodeStoreWorldAt; rw [h_xor]; rfl
              have dst0 : decodeStoreWorldAt linkedImage (st.pc + 2) = some (.base (.storeSlot .rax (8 * iterSlot)), 8) := by
                simpa using ev_decode_storeSlot h_st0 (by omega)
              have si1 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                (.xorEaxEax hrun dxor) (by simp only [nonCallStepEvents, dxor])
              have si2 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                (.storeSlot (st := { st with rax := 0#64, pc := st.pc + 2 }) hrun dst0 (by dsimp only; omega))
                (by simp only [nonCallStepEvents, dst0])
              rcases hsafe with ⟨hcnt_lt, hiterSafe⟩
              have hfm0 := ev_frameMatches_update hfm hiter hbound (v := 0#64)
              rcases hloop (env countSlot).toNat 0 (updateSlot env iterSlot 0#64)
                { st with rax := 0#64, stackMem := writeU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * iterSlot)) 0#64, pc := st.pc + 2 + 8 }
                (by omega) hcnt_lt
                (by simp [updateSlot, beq_false_of_ne hne_ci]) (by simp [updateSlot])
                hrun rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
                (Nat.le_max_left _ _) hfm0 hiterSafe with
                ⟨stL, totL, sFin, exL, hstepsL, htotL, hrunF, hpcF, hrspF, hrbxF, hrbpF,
                 hr12F, hr13F, hr14F, hr15F, hrsp0F, hdepF, halF, hlimF, hsavF, hradF, hwrtF, hretF,
                 hmaxF, hmemF, hfmF⟩
              exact ⟨2 + stL, 2 + totL, sFin,
                ev_trans_nil_left (ev_step_nil si1 (execStoreWorldLinkedWithEvents_single si2)) exL,
                by simp only [evalSWStmtStepBound]; dsimp only at hstepsL; omega,
                by simp only [evalSWStmtInclusiveStepBound]; dsimp only at htotL; omega,
                hrunF, hpcF, hrspF, hrbxF, hrbpF,
                hr12F, hr13F, hr14F, hr15F, hrsp0F, hdepF, halF, hlimF, hsavF, hradF, hwrtF, hretF,
                by simpa [swMaxCalleeCallStack] using hmaxF, hmemF, hfmF⟩
            · cases hv
      · cases hv
    · cases hv
  | pair s1 s2 ih1 ih2 =>
    intro defInit defInit' cur cur' rest rest' pc pc' hdef hm hv havoc env st hrun hpc halign halloc hstack hfm hsafe
    have ⟨d1, hdef1, hdef2⟩ : ∃ d1, checkSWStmtDefInit defInit s1 = some d1 ∧ checkSWStmtDefInit d1 s2 = some defInit' := by
      simp only [checkSWStmtDefInit] at hdef
      cases h1 : checkSWStmtDefInit defInit s1 with
      | none => rw [h1] at hdef; cases hdef
      | some d1 => rw [h1] at hdef; exact ⟨d1, rfl, hdef⟩
    unfold validateStoreWorldStmt at hv
    cases h1 : validateStoreWorldStmt numSlots linkTable s1 cur rest pc with
    | err => rw [h1] at hv; cases hv
    | ok c1 r1 p1 =>
      rw [h1] at hv
      rcases ev_validateStoreWorldStmt_pc_cursor s1 cur c1 rest r1 pc p1 hm h1 with ⟨hm1, _⟩
      rcases hsafe with ⟨hs1, hs2⟩
      have hstk1 : st.stackDepth + swMaxCalleeCallStack linkTable s1 ≤ st.stackLimit := by
        have := ev_le_nat_max_left (swMaxCalleeCallStack linkTable s1) (swMaxCalleeCallStack linkTable s2)
        simp only [swMaxCalleeCallStack] at hstack; omega
      rcases ih1 defInit d1 cur c1 rest r1 pc p1 hdef1 hm h1 havoc env st hrun hpc halign halloc hstk1 hfm hs1 with
        ⟨st1, tot1, post1, ex1, hsteps1, htot1, hrun1, hpc1, hrsp1, hrbx1, hrbp1, hr12_1, hr13_1, hr14_1, hr15_1,
         hrsp0_1, hdep1, hal1, hlim1, hsav1, hrad1, hwrt1, hret1, hmax1, hmem1, hfm1⟩
      have hErase1 := evalStoreWorldStmtWithEvents_erases cfg linkTable s1 env { mem := st.mem }
      have h1Fst : (evalStoreWorldStmtWithEvents cfg linkTable s1 env { mem := st.mem }).1 =
          (evalStoreWorldStmt linkTable s1 env { mem := st.mem }).1 := congrArg Prod.fst hErase1
      have h1Snd : (evalStoreWorldStmtWithEvents cfg linkTable s1 env { mem := st.mem }).2.1 =
          (evalStoreWorldStmt linkTable s1 env { mem := st.mem }).2 := congrArg Prod.snd hErase1
      have hstk2 : post1.stackDepth + swMaxCalleeCallStack linkTable s2 ≤ post1.stackLimit := by
        have := ev_le_nat_max_right (swMaxCalleeCallStack linkTable s1) (swMaxCalleeCallStack linkTable s2)
        rw [hdep1, hlim1]; simp only [swMaxCalleeCallStack] at hstack; omega
      have hs2' : SWStmtSafe linkTable post1.readable post1.writable s2
          (evalStoreWorldStmtWithEvents cfg linkTable s1 env { mem := st.mem }).1 { mem := post1.mem } := by
        rw [hrad1, hwrt1, h1Fst, hmem1, h1Snd]; exact hs2
      rcases ih2 d1 defInit' c1 cur' r1 rest' p1 pc' hdef2 hm1 hv havoc _ post1 hrun1 hpc1
        (by rw [hrsp1]; exact halign) (by rw [hal1]; exact halloc) hstk2 hfm1 hs2' with
        ⟨st2, tot2, post2, ex2, hsteps2, htot2, hrun2, hpc2, hrsp2, hrbx2, hrbp2, hr12_2, hr13_2, hr14_2, hr15_2,
         hrsp0_2, hdep2, hal2, hlim2, hsav2, hrad2, hwrt2, hret2, hmax2, hmem2, hfm2⟩
      have hweqEv : ({ mem := post1.mem } : World) = (evalStoreWorldStmtWithEvents cfg linkTable s1 env { mem := st.mem }).2.1 := by
        cases h : (evalStoreWorldStmtWithEvents cfg linkTable s1 env { mem := st.mem }).2.1
        simp only [h] at hmem1; simp [hmem1]
      have hweqBase : ({ mem := post1.mem } : World) = (evalStoreWorldStmt linkTable s1 env { mem := st.mem }).2 :=
        hweqEv.trans h1Snd
      have exAll := execStoreWorldLinkedWithEvents_trans ex1 ex2
      simp only [evalStoreWorldStmtWithEvents, evalSWStmtStepBound, evalSWStmtInclusiveStepBound]
      refine ⟨st1 + st2, tot1 + tot2, post2, ?_, ?_, ?_, hrun2, hpc2,
        hrsp2.trans hrsp1, hrbx2.trans hrbx1, hrbp2.trans hrbp1,
        hr12_2.trans hr12_1, hr13_2.trans hr13_1, hr14_2.trans hr14_1, hr15_2.trans hr15_1,
        hrsp0_2.trans hrsp0_1, hdep2.trans hdep1, hal2.trans hal1, hlim2.trans hlim1,
        hsav2.trans hsav1, hrad2.trans hrad1, hwrt2.trans hwrt1, hret2.trans hret1,
        ?_, ?_, ?_⟩
      · rw [hweqEv] at exAll; exact exAll
      · rw [h1Fst, hweqBase] at hsteps2; omega
      · rw [h1Fst, hweqBase] at htot2; omega
      · have hml := ev_le_nat_max_left (swMaxCalleeCallStack linkTable s1) (swMaxCalleeCallStack linkTable s2)
        have hmr := ev_le_nat_max_right (swMaxCalleeCallStack linkTable s1) (swMaxCalleeCallStack linkTable s2)
        have hM1 := ev_le_nat_max_left st.maxStackUsed (st.stackDepth + Nat.max (swMaxCalleeCallStack linkTable s1) (swMaxCalleeCallStack linkTable s2))
        have hM2 := ev_le_nat_max_right st.maxStackUsed (st.stackDepth + Nat.max (swMaxCalleeCallStack linkTable s1) (swMaxCalleeCallStack linkTable s2))
        rw [hdep1] at hmax2; simp only [swMaxCalleeCallStack]
        exact Nat.le_trans hmax2 (ev_nat_max_le (Nat.le_trans hmax1 (ev_nat_max_le hM1 (by omega))) (by omega))
      · rw [hweqEv] at hmem2; exact hmem2
      · rw [hweqEv] at hfm2; exact hfm2

/-- **General Instruction-Derived Machine-Event Refinement Theorem (`validateStoreWorldLinked_inclusive_events_sound`)**:
For ANY validated stateful `StoreWorldProg` and linked binary (`validateStoreWorldLinked ... = true`)
and ANY arity-respecting `cfg : ProtectedEventConfig`, concrete linked x86_64 execution produces
an instruction-derived machine event trace `machEvs` that is **EXACTLY EQUAL** (`machEvs = rEv.2.2`)
to the operational source trace `evalWithEvents cfg prog linkTable ...`, alongside full System V ABI,
inclusive modeled step budget, memory frame preservation, and concrete peak stack bound! -/
theorem validateStoreWorldLinked_inclusive_events_sound
    (cfg : ProtectedEventConfig)
    (prog : StoreWorldProg)
    (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateStoreWorldLinked prog callees callerChunks linkedImageChunks = true)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (hcfgArity : CalleeEventsArityOk cfg (callees.map LinkedCallee.toLinkEntry))
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound prog (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hsafe : SWProgSafe prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let rEv := evalWithEvents cfg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (machEvs : List ProtectedEvent) (post : CallLinkState),
      ExecStoreWorldLinkedWithRes linkedImageChunks.flatten callees havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      ExecStoreWorldLinkedWithEvents cfg linkedImageChunks.flatten callees havoc steps totalSteps
        machEvs (initCallLinkState init writable stackLimit stackMem0) post ∧
      machEvs = rEv.2.2 ∧
      steps ≤ swStepBound prog linkTable init ∧
      totalSteps ≤ swInclusiveStepBound prog linkTable init ∧
      post.halted = true ∧
      post.rax = rEv.1 ∧
      (∀ addr : BitVec 64, post.mem addr = rEv.2.1 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound prog linkTable := by
  dsimp only
  let linkTable := callees.map LinkedCallee.toLinkEntry
  let code := linkedImageChunks.flatten
  unfold validateStoreWorldLinked at hval; dsimp only at hval
  cases hsc : validateStoreWorldProg prog linkTable callerChunks with
  | false => rw [hsc] at hval; simp at hval
  | true =>
    rw [hsc] at hval; simp only [↓reduceIte] at hval
    cases hpref : validateStoreWorldCallerPrefix prog linkTable linkedImageChunks with
    | err => rw [hpref] at hval; cases hval
    | ok c3 r3 p3 =>
      rw [hpref] at hval
      unfold validateStoreWorldCallerPrefix at hpref
      split at hpref
      · rename_i hmeta
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta
        rcases hmeta with ⟨⟨⟨⟨⟨h4slots, hretSlot⟩, hfr16⟩, h8slots⟩, hfr_lt⟩, hwf⟩
        cases hpro : consumeBytesAt (prologueBytes prog.frameBytes) [] linkedImageChunks 0 with
        | err => rw [hpro] at hpref; cases hpref
        | ok c1 r1 p1 =>
          rw [hpro] at hpref; dsimp only at hpref
          cases hbody : validateStoreWorldStmt prog.numSlots linkTable prog.body c1 r1 p1 with
          | err => rw [hbody] at hpref; cases hpref
          | ok c2 r2 p2 =>
            rw [hbody] at hpref; dsimp only at hpref
            have hm0 : CursorMatches code [] linkedImageChunks 0 := ⟨by simp [code], Nat.zero_le _⟩
            rcases ev_cursorMatches_consumeAt hm0 hpro with ⟨hbPro, hm1, hp1, _⟩
            rcases ev_validateStoreWorldStmt_pc_cursor prog.body c1 c2 r1 r2 p1 p2 hm1 hbody with ⟨hm2, _⟩
            rcases ev_cursorMatches_consumeAt hm2 hpref with ⟨hbEpi, hm3, _, _⟩
            have hcalleeBytes := ev_validateCalleesStream_sound callees c3 r3 p3 hm3 hval
            rcases hsafe with ⟨hprogDef, hbodySafe⟩
            have ⟨dEnd, hdefBody, hret_def⟩ : ∃ dEnd, checkSWStmtDefInit [0, 1, 2, 3] prog.body = some dEnd ∧ prog.retSlot ∈ dEnd := by
              unfold checkSWProgDefInit at hprogDef
              cases hd : checkSWStmtDefInit [0, 1, 2, 3] prog.body with
              | none => rw [hd] at hprogDef; cases hprogDef
              | some dEnd => rw [hd] at hprogDef; exact ⟨dEnd, rfl, List.contains_iff_mem.mp hprogDef⟩
            have hlimF : 8 + prog.frameBytes ≤ stackLimit := by unfold swStaticStackBound at hstack; omega
            intro havoc
            rcases ev_exec_prologue (cfg := cfg) (callees := callees) (havoc := havoc) (stackMem0 := stackMem0)
              hbPro h4slots h8slots hfr_lt hlimF with
              ⟨s6, exPro, hrun6, hpc6, hrsp6, hrbx6, hrbp6, hr12_6, hr13_6, hr14_6, hr15_6,
               hrsp0_6, hdep6, hal6, hlim6, hmax6, hsav6, hrad6, hwrt6, hret6, hmem6, hfm6⟩
            have hp1_40 : p1 = 40 := by simpa [prologueBytes, List.length_append] using hp1
            have hstkB : s6.stackDepth + swMaxCalleeCallStack linkTable prog.body ≤ s6.stackLimit := by
              rw [hdep6, hlim6]; simpa [swStaticStackBound] using hstack
            have hsafe6 : SWStmtSafe linkTable s6.readable s6.writable prog.body
                (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := s6.mem } := by
              rw [hrad6, hwrt6, hmem6]; exact hbodySafe
            rcases validateStoreWorldStmt_linked_events_sound (cfg := cfg) hwf hcalleeBytes hres hcfgArity (by omega)
              prog.body [0, 1, 2, 3] dEnd c1 c2 r1 r2 p1 p2 hdefBody hm1 hbody
              havoc (initSlotEnv init.rdi init.rsi init.rdx init.rcx) s6
              hrun6 (by omega) (by rw [hrsp6]; exact ev_rsp_aligned_after_prologue init.rsp0 prog.frameBytes halign hfr16)
              (by rw [hal6]; exact h8slots) hstkB hfm6 hsafe6 with
              ⟨stB, totB, postB, exB, hstepsB, htotB, hrunB, hpcB, hrspB, hrbxB, hrbpB, hr12B, hr13B, hr14B, hr15B,
               hrsp0B, hdepB, halB, hlimB, hsavB, hradB, hwrtB, hretB, hmaxB, hmemB, hfmB⟩
            have ⟨h_er, h_e1⟩ := hasBytesAt_append.mp (show hasBytesAt code p2
              (loadSlotBytes .rax prog.retSlot ++ (([0x48, 0x81, 0xc4] ++ u32le prog.frameBytes) ++ ([0x5b] ++ [0xc3]))) from by simpa [epilogueBytes, List.append_assoc] using hbEpi)
            have ⟨h_add, h_e2⟩ := hasBytesAt_append.mp h_e1
            have ⟨h_pop, h_ret⟩ := hasBytesAt_append.mp h_e2
            have dRetSlot := ev_decode_loadSlot h_er (by omega)
            have dAdd : decodeStoreWorldAt code (p2 + 8) = some (.base (.addRspImm32 prog.frameBytes), 7) := by
              unfold decodeStoreWorldAt; rw [show p2 + 8 = p2 + (loadSlotBytes .rax prog.retSlot).length from rfl, h_add]
              have hle := leBytesToU32_u32le prog.frameBytes (by omega)
              have hmod : (BitVec.ofNat 32 prog.frameBytes).toNat = prog.frameBytes := by
                simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : prog.frameBytes < 2 ^ 32)]
              simp only [u32le, List.cons_append, List.nil_append]
              rw [ev_decode_addRsp_raw, hle, hmod]
            have dPop : decodeStoreWorldAt code (p2 + 8 + 7) = some (.base .popRbx, 1) := by
              unfold decodeStoreWorldAt; rw [show p2 + 8 + 7 = p2 + (loadSlotBytes .rax prog.retSlot).length + ([0x48, 0x81, 0xc4] ++ u32le prog.frameBytes).length by simp, h_pop]; rfl
            have dRet : decodeStoreWorldAt code (p2 + 8 + 7 + 1) = some (.base .ret, 1) := by
              unfold decodeStoreWorldAt; rw [show p2 + 8 + 7 + 1 = p2 + (loadSlotBytes .rax prog.retSlot).length + ([0x48, 0x81, 0xc4] ++ u32le prog.frameBytes).length + ([0x5b] : List UInt8).length by simp, h_ret]; rfl
            have halPostB : postB.stackAlloc = prog.frameBytes := halB.trans hal6
            have hdepPostB : postB.stackDepth = 8 + prog.frameBytes := hdepB.trans hdep6
            have hsavPostB : postB.savedRbx = [init.rbx0] := hsavB.trans hsav6
            let retV := (evalStoreWorldStmtWithEvents cfg linkTable prog.body (initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := s6.mem }).1 prog.retSlot
            let sE1 : CallLinkState := { postB with rax := retV, pc := p2 + 8 }
            let sE2 : CallLinkState := { postB with rax := retV, rsp := postB.rsp + BitVec.ofNat 64 prog.frameBytes, stackDepth := postB.stackDepth - prog.frameBytes, stackAlloc := postB.stackAlloc - prog.frameBytes, pc := p2 + 8 + 7 }
            let sE3 : CallLinkState := { postB with rax := retV, rbx := init.rbx0, rsp := postB.rsp + BitVec.ofNat 64 prog.frameBytes + 8#64, stackDepth := postB.stackDepth - prog.frameBytes - 8, stackAlloc := postB.stackAlloc - prog.frameBytes, savedRbx := [], pc := p2 + 8 + 7 + 1 }
            have se1 : StepStoreWorldLinkedWithEvents cfg code callees havoc 1 [] postB sE1 := by
              have h := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                (.loadSlot (st := postB) hrunB (by rw [hpcB]; exact dRetSlot) (by omega))
                (by simp only [nonCallStepEvents, hpcB, dRetSlot])
              rw [hfmB prog.retSlot hretSlot hret_def] at h
              simpa [sE1, retV, hpcB] using h
            have se2 : StepStoreWorldLinkedWithEvents cfg code callees havoc 1 [] sE1 sE2 := by
              have h := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                (.addRspImm32 (st := sE1) hrunB (by dsimp only [sE1]; exact dAdd) (by dsimp only [sE1]; omega) (by dsimp only [sE1]; omega))
                (by simp only [nonCallStepEvents, sE1, dAdd])
              simpa [sE2, sE1] using h
            have se3 : StepStoreWorldLinkedWithEvents cfg code callees havoc 1 [] sE2 sE3 := by
              have h := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
                (.popRbx (st := sE2) hrunB (by dsimp only [sE2]; exact dPop) hsavPostB (by dsimp only [sE2]; omega) (by dsimp only [sE2]; omega))
                (by simp only [nonCallStepEvents, sE2, dPop])
              simpa [sE3, sE2] using h
            have se4 := ev_step_nonMem (cfg := cfg) (callees := callees) (havoc := havoc)
              (.ret (st := sE3) hrunB (by dsimp only [sE3]; exact dRet) (by dsimp only [sE3]; omega) (by dsimp only [sE3]; omega) rfl)
              (by simp only [nonCallStepEvents, sE3, dRet])
            have exAll := ev_trans_nil_left exPro
              (ev_trans_nil_right exB
                (ev_step_nil se1 (ev_step_nil se2 (ev_step_nil se3 (execStoreWorldLinkedWithEvents_single se4)))))
            rw [hmem6] at exAll
            have hrspFin : sE3.rsp + 8#64 = init.rsp0 + 8#64 := by
              dsimp only [sE3]
              rw [hrspB, hrsp6, BitVec.sub_add_cancel, BitVec.sub_add_cancel]
            have hErase := evalWithEvents_erases_to_evalStoreWorldProg cfg prog linkTable
              init.rdi init.rsi init.rdx init.rcx init.mem0
            have hmemEq : (evalWithEvents cfg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2.1 =
                (evalStoreWorldProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
              congrArg Prod.snd hErase
            have hframe_spec : memFramePreserved init.mem0
                (evalWithEvents cfg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2.1 writable := by
              rw [hmemEq]
              unfold evalStoreWorldProg
              apply evalStoreWorldStmt_frame_preserved linkTable _ prog.body init.readable writable _ { mem := init.mem0 } hbodySafe
              intro e he
              rcases List.mem_map.mp he with ⟨lc, hlc, rfl⟩
              exact hframes lc hlc
            have hmemFin : ∀ addr, sE3.mem addr =
                (evalWithEvents cfg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2.1 addr := by
              intro addr; dsimp only [sE3]; rw [hmemB, hmem6]; rfl
            have hframe_post : memFramePreserved init.mem0 sE3.mem writable := by
              intro addr hout; rw [hmemFin addr]; exact hframe_spec addr hout
            refine ⟨6 + (stB + 4), 6 + (totB + 4),
              (evalWithEvents cfg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2.2,
              { sE3 with rsp := sE3.rsp + 8#64, halted := true },
              execStoreWorldLinkedLogged_erases_to_linked exAll, exAll, rfl, ?_, ?_, rfl,
              by dsimp only [sE3, retV]; rw [hmem6]; rfl, hmemFin, hframe_post,
              rfl, hrbpB.trans hrbp6, hr12B.trans hr12_6, hr13B.trans hr13_6,
              hr14B.trans hr14_6, hr15B.trans hr15_6, hrspFin, hretB.trans hret6, ?_⟩
            · unfold swStepBound; rw [hmem6] at hstepsB; omega
            · unfold swInclusiveStepBound; rw [hmem6] at htotB; omega
            · unfold swStaticStackBound
              dsimp only [sE3]
              rw [hmax6, hdep6] at hmaxB
              have h1 := ev_le_nat_max_left (8 + prog.frameBytes) (8 + prog.frameBytes + swMaxCalleeCallStack linkTable prog.body)
              have h2 := ev_le_nat_max_right (8 + prog.frameBytes) (8 + prog.frameBytes + swMaxCalleeCallStack linkTable prog.body)
              exact Nat.le_trans hmaxB (ev_nat_max_le (by omega) (by omega))
      · cases hpref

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

def transientWriteRestoreChunks : List (List UInt8) :=
  emitSWProgChunks transientWriteRestoreProg []

def benignNoopChunks : List (List UInt8) :=
  emitSWProgChunks benignNoopProg []

def transientWriteRestoreEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 8)]
  hasWorldToken := true

private theorem transientWriteRestore_validated :
    validateStoreWorldLinked transientWriteRestoreProg [] transientWriteRestoreChunks transientWriteRestoreChunks = true := rfl

private theorem benignNoop_validated :
    validateStoreWorldLinked benignNoopProg [] benignNoopChunks benignNoopChunks = true := rfl

private theorem transientWriteRestore_safe :
    checkStoreWorldSafeWithCallees transientWriteRestoreProg [] transientWriteRestoreEntryPre [] = true := rfl

private theorem benignNoop_safe :
    checkStoreWorldSafeWithCallees benignNoopProg [] transientWriteRestoreEntryPre [] = true := rfl

/-- **Concrete x86_64 Machine-Level Transient Unauthorized Write+Restore Negative Control
(`neg_machine_transient_unauthorized_write_detected`)**:
Compiles BOTH `benignNoopProg` and `transientWriteRestoreProg` to real x86_64 machine bytes and
proves directly on `ExecStoreWorldLinkedWithEvents` that:
1. Both binaries terminate with IDENTICAL final machine outputs `(postR.rax = postB.rax ∧ ∀ a, postR.mem a = postB.mem a)`,
2. `benignNoopChunks.flatten`'s instruction-derived machine trace `evsB` IS authorized,
3. `transientWriteRestoreChunks.flatten`'s instruction-derived machine trace `evsR` is REJECTED
   by `¬ EventTraceAuthorized transientNoDirectPolicy evsR`! -/
theorem neg_machine_transient_unauthorized_write_detected
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstackB : swStaticStackBound benignNoopProg [] ≤ stackLimit)
    (hstackR : swStaticStackBound transientWriteRestoreProg [] ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat transientWriteRestoreEntryPre init writable) :
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (stepsB totalB stepsR totalR : Nat)
      (evsB evsR : List ProtectedEvent) (postB postR : CallLinkState),
      ExecStoreWorldLinkedWithEvents (transientProtCfg init.rdi) benignNoopChunks.flatten [] havoc
        stepsB totalB evsB (initCallLinkState init writable stackLimit stackMem0) postB ∧
      ExecStoreWorldLinkedWithEvents (transientProtCfg init.rdi) transientWriteRestoreChunks.flatten [] havoc
        stepsR totalR evsR (initCallLinkState init writable stackLimit stackMem0) postR ∧
      postB.halted = true ∧
      postR.halted = true ∧
      postR.rax = postB.rax ∧
      (∀ addr : BitVec 64, postR.mem addr = postB.mem addr) ∧
      EventTraceAuthorized transientNoDirectPolicy evsB ∧
      ¬ EventTraceAuthorized transientNoDirectPolicy evsR := by
  have hsafeB : SWProgSafe benignNoopProg ([] : List LinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable :=
    checkStoreWorldSafeWithCallees_sound_raw benignNoopProg [] transientWriteRestoreEntryPre []
      benignNoop_safe (SWPreMapSound.nil []) init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable hpre
  have hsafeR : SWProgSafe transientWriteRestoreProg ([] : List LinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable :=
    checkStoreWorldSafeWithCallees_sound_raw transientWriteRestoreProg [] transientWriteRestoreEntryPre []
      transientWriteRestore_safe (SWPreMapSound.nil []) init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable hpre
  have harityNil : CalleeEventsArityOk (transientProtCfg init.rdi) ([] : List LinkEntry) := by
    intro idx e hget; simp at hget
  have hneg := neg_transient_unauthorized_write_detected init.rdi init.mem0
  have hignB : evalWithEvents (transientProtCfg init.rdi) benignNoopProg [] init.rdi init.rsi init.rdx init.rcx init.mem0 =
      evalWithEvents (transientProtCfg init.rdi) benignNoopProg [] init.rdi 0#64 0#64 0#64 init.mem0 := by
    simp [evalWithEvents, benignNoopProg, evalStoreWorldStmtWithEvents, updateSlot]
  have hignR : evalWithEvents (transientProtCfg init.rdi) transientWriteRestoreProg [] init.rdi init.rsi init.rdx init.rcx init.mem0 =
      evalWithEvents (transientProtCfg init.rdi) transientWriteRestoreProg [] init.rdi 0#64 0#64 0#64 init.mem0 := by
    simp [evalWithEvents, transientWriteRestoreProg, evalStoreWorldStmtWithEvents, initSlotEnv, updateSlot]
  intro havoc
  rcases validateStoreWorldLinked_inclusive_events_sound (transientProtCfg init.rdi)
      benignNoopProg [] benignNoopChunks benignNoopChunks benignNoop_validated
      (fun _ h => by cases h) (fun _ h => by cases h) harityNil
      init writable stackLimit stackMem0 halign hstackB hdisj hsafeB havoc with
    ⟨stepsB, totalB, evsB, postB, _, hexB, hevsB, _, _, hhaltB, hraxB, hmemB, _⟩
  rcases validateStoreWorldLinked_inclusive_events_sound (transientProtCfg init.rdi)
      transientWriteRestoreProg [] transientWriteRestoreChunks transientWriteRestoreChunks transientWriteRestore_validated
      (fun _ h => by cases h) (fun _ h => by cases h) harityNil
      init writable stackLimit stackMem0 halign hstackR hdisj hsafeR havoc with
    ⟨stepsR, totalR, evsR, postR, _, hexR, hevsR, _, _, hhaltR, hraxR, hmemR, _⟩
  simp only [List.map_nil] at hevsB hraxB hmemB hevsR hraxR hmemR
  have herB := evalWithEvents_erases_to_evalStoreWorldProg (transientProtCfg init.rdi) benignNoopProg []
    init.rdi 0#64 0#64 0#64 init.mem0
  have herR := evalWithEvents_erases_to_evalStoreWorldProg (transientProtCfg init.rdi) transientWriteRestoreProg []
    init.rdi 0#64 0#64 0#64 init.mem0
  have herB1 : (evalWithEvents (transientProtCfg init.rdi) benignNoopProg [] init.rdi 0#64 0#64 0#64 init.mem0).1 =
      (evalStoreWorldProg benignNoopProg [] init.rdi 0#64 0#64 0#64 init.mem0).1 := congrArg Prod.fst herB
  have herR1 : (evalWithEvents (transientProtCfg init.rdi) transientWriteRestoreProg [] init.rdi 0#64 0#64 0#64 init.mem0).1 =
      (evalStoreWorldProg transientWriteRestoreProg [] init.rdi 0#64 0#64 0#64 init.mem0).1 := congrArg Prod.fst herR
  have herB2 : (evalWithEvents (transientProtCfg init.rdi) benignNoopProg [] init.rdi 0#64 0#64 0#64 init.mem0).2.1 =
      (evalStoreWorldProg benignNoopProg [] init.rdi 0#64 0#64 0#64 init.mem0).2 := congrArg Prod.snd herB
  have herR2 : (evalWithEvents (transientProtCfg init.rdi) transientWriteRestoreProg [] init.rdi 0#64 0#64 0#64 init.mem0).2.1 =
      (evalStoreWorldProg transientWriteRestoreProg [] init.rdi 0#64 0#64 0#64 init.mem0).2 := congrArg Prod.snd herR
  refine ⟨stepsB, totalB, stepsR, totalR, evsB, evsR, postB, postR, hexB, hexR, hhaltB, hhaltR, ?_, ?_, ?_, ?_⟩
  · rw [hraxR, hraxB, hignR, hignB, herR1, herB1, hneg.1]
  · intro addr
    rw [hmemR addr, hmemB addr, hignR, hignB, herR2, herB2, hneg.1]
  · rw [hevsB, hignB]; exact hneg.2.1
  · rw [hevsR, hignR]; exact hneg.2.2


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
`concreteCallees` (derived via `derive_child_interface`), an arity-respecting `callerCfg`, and
validated linked machine bytes `validateStoreWorldLinked C concreteCallees callerChunks linkedImageChunks = true` yields:
1. Concrete linked x86_64 execution (`ExecStoreWorldLinkedWithRes` + instruction-derived logged
   `ExecStoreWorldLinkedWithEvents`) universally over arbitrary `stackMem0 : Mem` and ALL `havoc`,
2. **Exact machine-to-source trace equality (`machEvs = rEv.2.2`) AND direct machine-trace authorization
   (`EventTraceAuthorized (callerPolicy ...) machEvs`)** on the instruction-derived machine log `machEvs`,
3. Composed behavioral postcondition `callerPost` directly on the machine output `(post.rax, post.mem)`,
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
    (hcfgArity : ∀ a0 a1 a2 a3 mem,
      CalleeEventsArityOk (callerCfg a0 a1 a2 a3 mem) (concreteCallees.map LinkedCallee.toLinkEntry))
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
      machEvs = rEv.2.2 ∧
      EventTraceAuthorized (callerPolicy init.rdi init.rsi init.rdx init.rcx init.mem0) machEvs ∧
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
  refine ⟨hevAuth, ?_⟩
  intro havoc
  rcases validateStoreWorldLinked_inclusive_events_sound
    (callerCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
    C concreteCallees callerChunks linkedImageChunks
    hval hframes hres (hcfgArity init.rdi init.rsi init.rdx init.rcx init.mem0)
    init writable stackLimit stackMem0 halign hstack hdisj hsafe havoc with
    ⟨steps, totalSteps, machEvs, post, hex, hexLog, hmachEvEq, hsteps, htot, hhalt, hrax, hmem, hfr,
     hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hmachAuth : EventTraceAuthorized (callerPolicy init.rdi init.rsi init.rdx init.rcx init.mem0) machEvs := by
    rw [hmachEvEq]; exact hevAuth
  have hmemFn : post.mem =
      (evalWithEvents (callerCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
        C (concreteCallees.map LinkedCallee.toLinkEntry) init.rdi init.rsi init.rdx init.rcx init.mem0).2.1 :=
    funext hmem
  have hpostMach : callerPost init.rdi init.rsi init.rdx init.rcx init.mem0 post.rax post.mem := by
    rw [hrax, hmemFn]; exact hpostSrc
  exact ⟨steps, totalSteps, machEvs, post, hex, hexLog, hmachEvEq, hmachAuth,
    hsteps, htot, hhalt, hrax, hmem, hpostMach, hfr, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩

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
    (hcfgArity : ∀ a0 a1 a2 a3 mem,
      CalleeEventsArityOk (callerCfg a0 a1 a2 a3 mem) [ci.lc.toLinkEntry])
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
      machEvs = rEv.2.2 ∧
      EventTraceAuthorized (callerPolicy init.rdi init.rsi init.rdx init.rcx init.mem0) machEvs ∧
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
    [ci.lc] (.cons ci.iface .nil) hcfgArity callerChunks linkedImageChunks hval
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

private theorem osStepGpuDrawCfg_arity_ok (sysPtr reqPtr a2 a3 : BitVec 64) (mem : Mem) :
    CalleeEventsArityOk (osStepGpuDrawCfg sysPtr reqPtr a2 a3 mem)
      (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry) := by
  intro idx e hget b0 b1 b2 b3 c0 c1 c2 c3 m h0 h1 _ _
  match idx with
  | 0 =>
    simp only [osStepGpuDrawCallees, List.map_cons, List.map_nil, List.getElem?_cons_zero,
      Option.some.injEq] at hget
    subst hget
    have ha : (gpuCapAuthorityInterface osStepCapAuthOff).lc.toLinkEntry.contract.arity = 2 := rfl
    have h0' : b0 = c0 := h0 (by rw [ha]; decide)
    have h1' : b1 = c1 := h1 (by rw [ha]; decide)
    simp only [osStepGpuDrawCfg, gpuCapAuthorityCallEvents, h0', h1']
  | 1 =>
    simp only [osStepGpuDrawCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    have ha : (gpuFbCommitInterface osStepFbCommitOff).lc.toLinkEntry.contract.arity = 2 := rfl
    have h0' : b0 = c0 := h0 (by rw [ha]; decide)
    have h1' : b1 = c1 := h1 (by rw [ha]; decide)
    simp only [osStepGpuDrawCfg, gpuFbCommitCallEvents, h0', h1']
  | n + 2 =>
    simp only [osStepGpuDrawCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
      List.getElem?_nil] at hget
    cases hget

private theorem osStepGpuDrawCallees_wf :
    linkTableWellFormed (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry) = true := by
  simp only [osStepGpuDrawCallees, gpuCapAuthorityInterface, gpuFbCommitInterface,
    derive_child_interface, gpuCapAuthorityLinkedCallee, gpuFbCommitLinkedCallee,
    strengthenLinkedCalleePre2, gpuCapAuthoritySWCallee, gpuFbCommitSWCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, LinkedCallee.toLinkEntry,
    List.map_cons, List.map_nil, linkTableWellFormed, linkTargetsDistinctAux]
  decide

private theorem osStepGpuDrawCallees_fuel_det :
    ∀ lc ∈ osStepGpuDrawCallees, CalleeExecFuelDet lc.execFn := by
  intro lc hmem
  simp only [osStepGpuDrawCallees, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl
  · exact execSWLinkedCalleeInclusiveFn_fuel_det [] _ _
  · exact execSWLinkedCalleeInclusiveFn_fuel_det [] _ _

/-- **Full End-to-End Compositional Certification of `os_step` (`osStepGpuDraw_certified`)**:
Instantiates `parametric_caller_composition` with `gpuCapAuthorityInterface` and
`gpuFbCommitInterface` (both derived via `derive_child_interface` — ZERO axioms, ZERO child
instruction unfolding!), and proves DIRECTLY on the instruction-derived linked x86_64 machine
trace `machEvs`:
1. `machEvs = rEv.2.2` AND `EventTraceAuthorized (gpuCompositePolicy init.rdi init.mem0) machEvs`,
2. Universal prefix authorization and halting determinism over ALL `ExecStoreWorldLinkedWithEvents`
   executions from `initCallLinkState` (every partial prefix is authorized, and every halting
   execution produces the unique `machEvs = rEv.2.2` and `post`). -/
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
      machEvs = rEv.2.2 ∧
      EventTraceAuthorized (gpuCompositePolicy init.rdi init.mem0) machEvs ∧
      (∀ (steps' totalSteps' : Nat) (machEvs' : List ProtectedEvent) (post' : CallLinkState),
        ExecStoreWorldLinkedWithEvents (osStepGpuDrawCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
          osStepGpuDrawLinkedChunks.flatten osStepGpuDrawCallees havoc
          steps' totalSteps' machEvs' (initCallLinkState init writable stackLimit stackMem0) post' →
        EventTraceAuthorized (gpuCompositePolicy init.rdi init.mem0) machEvs' ∧
        (post'.halted = true → machEvs' = rEv.2.2 ∧ post' = post)) ∧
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
      post.maxStackUsed ≤ swStaticStackBound osStepGpuDrawProg lt := by
  have hcomp :=
    parametric_caller_composition osStepGpuDrawProg [gpuCapAuthoritySpec, gpuFbCommitSpec]
      osStepGpuDrawCfg (fun sysPtr _ _ _ mem => gpuCompositePolicy sysPtr mem)
      osStepGpuDrawPre osStepGpuDrawPost
      osStepGpuDraw_parametric_source_ok
      osStepGpuDrawCallees
      (.cons (gpuCapAuthorityInterface osStepCapAuthOff).iface
        (.cons (gpuFbCommitInterface osStepFbCommitOff).iface .nil))
      osStepGpuDrawCfg_arity_ok
      osStepGpuDrawCallerChunks osStepGpuDrawLinkedChunks osStepGpuDraw_validated
      init writable stackLimit stackMem0 halign hstack hdisj hpre
  rcases hcomp with ⟨hevAuth, hmach⟩
  refine ⟨hevAuth, ?_⟩
  intro havoc
  rcases hmach havoc with
    ⟨steps, totalSteps, machEvs, post, hex, hexLog, hmachEq, hmachAuth,
     hsteps, htot, hhalt, hrax, hmem, hpost, hfr,
     hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hall := execStoreWorldLinkedWithEvents_all_traces_authorized
    osStepGpuDrawCallees_wf osStepGpuDrawCallees_fuel_det hexLog hhalt hmachAuth
  refine ⟨steps, totalSteps, machEvs, post, hex, hexLog, hmachEq, hmachAuth, ?_,
    hsteps, htot, hhalt, hrax, hmem, hpost, hfr,
    hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  intro steps' totalSteps' machEvs' post' hAny
  rcases hall steps' totalSteps' machEvs' post' hAny with ⟨hAuth', hDet'⟩
  exact ⟨hAuth', fun hh => let ⟨he, hp⟩ := hDet' hh; ⟨he.trans hmachEq, hp⟩⟩


/-! ============================================================================
    SECTION 4: ALL 5 Acceptance-Test Theorems + Constructive Non-Vacuity Witnesses
    ============================================================================ -/

private theorem gpuFbCommit_machine_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound gpuFbCommitProg [] ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpreSW : SWEntryPreSatRaw gpuFbCommitEntryPre init.rdi init.rsi init.rdx init.rcx init.readable writable)
    (hd : GpuBuffersDisjoint init.rdi init.rsi) :
    let cfg := gpuFbCommitSpec.bodyCfg init.rdi init.rsi init.rdx init.rcx init.mem0
    let rSink := evalWithEvents cfg gpuFbCommitProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (machEvs : List ProtectedEvent) (post : CallLinkState),
      ExecStoreWorldLinkedWithEvents cfg gpuFbCommitChunks.flatten [] havoc
        steps totalSteps machEvs (initCallLinkState init writable stackLimit stackMem0) post ∧
      machEvs = rSink.2.2 ∧
      EventTraceAuthorized gpuFbCommitBodyPolicy machEvs ∧
      post.halted = true ∧
      post.rax = rSink.1 ∧
      (∀ addr : BitVec 64, post.mem addr = rSink.2.1 addr) ∧
      (∀ (steps' totalSteps' : Nat) (machEvs' : List ProtectedEvent) (post' : CallLinkState),
        ExecStoreWorldLinkedWithEvents cfg gpuFbCommitChunks.flatten [] havoc
          steps' totalSteps' machEvs' (initCallLinkState init writable stackLimit stackMem0) post' →
        EventTraceAuthorized gpuFbCommitBodyPolicy machEvs' ∧
        (post'.halted = true → machEvs' = rSink.2.2 ∧ post' = post)) := by
  have hsafe : SWProgSafe gpuFbCommitProg ([] : List LinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable :=
    checkStoreWorldSafeWithCallees_sound_raw gpuFbCommitProg [] gpuFbCommitEntryPre []
      gpuFbCommit_safe (SWPreMapSound.nil [])
      init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable hpreSW
  have harity : CalleeEventsArityOk
      (gpuFbCommitSpec.bodyCfg init.rdi init.rsi init.rdx init.rcx init.mem0) ([] : List LinkEntry) := by
    intro idx e hget; simp at hget
  have hsinkEv := (gpuFbCommit_eval_spec init.rdi init.rsi init.rdx init.rcx init.mem0 hd).2
  dsimp only
  intro havoc
  rcases validateStoreWorldLinked_inclusive_events_sound
      (gpuFbCommitSpec.bodyCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
      gpuFbCommitProg [] gpuFbCommitChunks gpuFbCommitChunks gpuFbCommit_validated
      (fun _ h => by cases h) (fun _ h => by cases h) harity
      init writable stackLimit stackMem0 halign hstack hdisj hsafe havoc with
    ⟨steps, totalSteps, machEvs, post, _, hexLog, hmachEq, _, _, hhalt, hrax, hmem, _⟩
  simp only [List.map_nil] at hmachEq hrax hmem
  have hmachAuth : EventTraceAuthorized gpuFbCommitBodyPolicy machEvs := by
    rw [hmachEq]; exact hsinkEv
  have hall := execStoreWorldLinkedWithEvents_all_traces_authorized
    (callees := []) rfl (fun _ h => by cases h) hexLog hhalt hmachAuth
  refine ⟨steps, totalSteps, machEvs, post, hexLog, hmachEq, hmachAuth, hhalt, hrax, hmem, ?_⟩
  intro steps' totalSteps' machEvs' post' hAny
  rcases hall steps' totalSteps' machEvs' post' hAny with ⟨hAuth', hDet'⟩
  exact ⟨hAuth', fun hh => let ⟨he, hp⟩ := hDet' hh; ⟨he.trans hmachEq, hp⟩⟩

private theorem osStepGpuDraw_denied_trace_exact
    (sysPtr reqPtr a2 a3 : BitVec 64) (mem : Mem) (readable writable : List MemRange)
    (hpre : osStepGpuDrawPre sysPtr reqPtr a2 a3 mem readable writable)
    (hdenied : gpuAuthorityApprovesMem sysPtr mem GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) = false) :
    (evalWithEvents (osStepGpuDrawCfg sysPtr reqPtr a2 a3 mem)
      osStepGpuDrawProg (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry)
      sysPtr reqPtr a2 a3 mem).2.2 =
    [.invokeAuthority GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) none] := by
  have hpre0_spec : gpuCapAuthoritySpec.precond sysPtr reqPtr 0#64 0#64 mem readable writable := by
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
    sysPtr reqPtr 0#64 0#64 mem readable writable
    (((gpuCapAuthorityInterface osStepCapAuthOff).iface.precond_iff
      sysPtr reqPtr 0#64 0#64 mem readable writable).mpr hpre0_spec)
  rcases hpost0 with ⟨_, _, _, _, _, _, hauth_res⟩
  simp only [hdenied, Bool.false_eq_true, ↓reduceIte] at hauth_res
  have hcond_false : ((if (gpuCapAuthorityInterface osStepCapAuthOff).lc.contract.specRet
      sysPtr reqPtr 0#64 0#64 mem == 0#64 then 1#64 else 0#64) != 0#64) = false := by
    rw [hauth_res.1]; decide
  simp only [evalWithEvents, osStepGpuDrawProg, osStepGpuDrawCallees,
    evalStoreWorldStmtWithEvents, osStepGpuDrawCfg, gpuCapAuthorityCallEvents,
    initSlotEnv, updateSlot, evalArgAt, evalScalarBinOp,
    Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
    List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, LinkedCallee.toLinkEntry, List.append_nil,
    hcond_false, hdenied]

/-- **Acceptance Test 1 (`gpu_draw_approved_path_succeeds`)**:
Valid principal + live surface + matching generation + `GPU_RIGHT_DRAW` ->
1. `@cap_authority` issues `DrawPermit<principal, surface, generation, GPU_RIGHT_DRAW>`,
2. `@gpu_fb_commit` consumes `DrawPermit` and updates the target framebuffer pixel to `req_rgba`,
3. Linked x86_64 execution of `os_step` returns `GPU_RC_OK` (`0#64`) with updated framebuffer
   under ALL `stackMem0` and ALL adversarial `havoc`, AND
4. Instruction-derived linked x86_64 machine trace `machEvs` EQUALS the source trace `rEv.2.2`,
   is EXACTLY `[invokeAuthority ... (some permit), commitProtectedSink ... (some permit)]`,
   satisfies `EventTraceAuthorized (gpuCompositePolicy init.rdi init.mem0) machEvs` directly on the
   machine trace, and holds universally across ALL partial prefixes and halting executions! -/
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
    ∃ (steps totalSteps : Nat) (machEvs : List ProtectedEvent) (post : CallLinkState),
      ExecStoreWorldLinkedWithRes osStepGpuDrawLinkedChunks.flatten osStepGpuDrawCallees havoc
        steps totalSteps (initCallLinkState init writable stackLimit stackMem0) post ∧
      ExecStoreWorldLinkedWithEvents (osStepGpuDrawCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
        osStepGpuDrawLinkedChunks.flatten osStepGpuDrawCallees havoc
        steps totalSteps machEvs (initCallLinkState init writable stackLimit stackMem0) post ∧
      machEvs = rEv.2.2 ∧
      machEvs = [.invokeAuthority GPU_CAP_AUTH_ID req (some permit),
                 .commitProtectedSink GPU_FB_SINK_ID req.objectId (some permit)] ∧
      EventTraceAuthorized (gpuCompositePolicy init.rdi init.mem0) machEvs ∧
      (∀ (steps' totalSteps' : Nat) (machEvs' : List ProtectedEvent) (post' : CallLinkState),
        ExecStoreWorldLinkedWithEvents (osStepGpuDrawCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
          osStepGpuDrawLinkedChunks.flatten osStepGpuDrawCallees havoc
          steps' totalSteps' machEvs' (initCallLinkState init writable stackLimit stackMem0) post' →
        EventTraceAuthorized (gpuCompositePolicy init.rdi init.mem0) machEvs' ∧
        (post'.halted = true →
          machEvs' = [.invokeAuthority GPU_CAP_AUTH_ID req (some permit),
                      .commitProtectedSink GPU_FB_SINK_ID req.objectId (some permit)] ∧
          post' = post)) ∧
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
  rcases hmach havoc with
    ⟨steps, totalSteps, machEvs, post, hex, hexLog, hmachEq, hmachAuth, hall,
     _, _, hhalt, _, _, hpost, _⟩
  simp only [osStepGpuDrawPost, hvalid, ↓reduceIte] at hpost
  refine ⟨steps, totalSteps, machEvs, post, hex, hexLog, hmachEq, hmachEq.trans hev_exact,
    hmachAuth, ?_, hhalt, hpost.1, hpost.2⟩
  intro steps' totalSteps' machEvs' post' hAny
  rcases hall steps' totalSteps' machEvs' post' hAny with ⟨hAuth', hDet'⟩
  exact ⟨hAuth', fun hh => let ⟨he, hp⟩ := hDet' hh; ⟨he.trans hev_exact, hp⟩⟩

/-- **Acceptance Test 2 (`gpu_draw_missing_permit_rejected`)**:
Attempting a GPU framebuffer commit with an ABSENT permit (`permit_valid = 0` or `none`):
1. Certified `@gpu_fb_commit` rejects fail-closed (`ret = GPU_ERR_CAP_DENIED`), performs ZERO
   framebuffer mutation, emits ZERO commit/unauthorized events (`evs = []`), and satisfies
   `EventTraceAuthorized` on BOTH its source trace AND concrete x86_64 machine trace `machEvs`,
2. Protocol `EventTraceAuthorized` REJECTS ANY trace attempting `commitProtectedSink GPU_FB_SINK_ID s none`,
3. End-to-end `os_step` when the caller has no valid capability (`cap_valid = 0`) rejects fail-closed
   (`ret = GPU_ERR_CAP_DENIED`), performs ZERO framebuffer mutation, and on concrete linked x86_64
   machine execution emits EXACTLY `[invokeAuthority GPU_CAP_AUTH_ID req none]` with direct
   `EventTraceAuthorized (gpuCompositePolicy sysPtr mem) machEvs` and universal trace determinism! -/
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
      EventTraceAuthorized (gpuCompositePolicy sysPtr mem) rRoot.2.2) ∧
    -- Part D1: Concrete x86_64 machine rejection of @gpu_fb_commit with direct machine-trace auth
    (∀ (init : MemAbiInitState) (stackLimit : Nat) (stackMem0 : Mem),
      init.rdi = sysPtr → init.rsi = reqPtr → init.rdx = a2 → init.rcx = a3 →
      init.mem0 = mem → init.readable = readable →
      init.rsp0.toNat % 16 = 8 →
      swStaticStackBound gpuFbCommitProg [] ≤ stackLimit →
      StackMemDisjoint init.rsp0 stackLimit readable writable →
      SWEntryPreSatRaw gpuFbCommitEntryPre sysPtr reqPtr a2 a3 readable writable →
      ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps totalSteps : Nat) (machEvs : List ProtectedEvent) (post : CallLinkState),
        ExecStoreWorldLinkedWithEvents (gpuFbCommitSpec.bodyCfg sysPtr reqPtr a2 a3 mem)
          gpuFbCommitChunks.flatten [] havoc
          steps totalSteps machEvs (initCallLinkState init writable stackLimit stackMem0) post ∧
        machEvs = rSink.2.2 ∧
        EventTraceAuthorized gpuFbCommitBodyPolicy machEvs ∧
        post.halted = true ∧
        post.rax = GPU_ERR_CAP_DENIED ∧
        gpuFramebufferUnchanged sysPtr mem post.mem ∧
        (∀ (steps' totalSteps' : Nat) (machEvs' : List ProtectedEvent) (post' : CallLinkState),
          ExecStoreWorldLinkedWithEvents (gpuFbCommitSpec.bodyCfg sysPtr reqPtr a2 a3 mem)
            gpuFbCommitChunks.flatten [] havoc
            steps' totalSteps' machEvs' (initCallLinkState init writable stackLimit stackMem0) post' →
          EventTraceAuthorized gpuFbCommitBodyPolicy machEvs' ∧
          (post'.halted = true → machEvs' = rSink.2.2 ∧ post' = post))) ∧
    -- Part D2: Concrete linked x86_64 machine rejection of os_step (cap_valid = 0) with exact denied machEvs
    (readU64 mem sysPtr = 0#64 →
      ∀ (init : MemAbiInitState) (stackLimit : Nat) (stackMem0 : Mem),
      init.rdi = sysPtr → init.rsi = reqPtr → init.rdx = a2 → init.rcx = a3 →
      init.mem0 = mem → init.readable = readable →
      init.rsp0.toNat % 16 = 8 →
      swStaticStackBound osStepGpuDrawProg (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit →
      StackMemDisjoint init.rsp0 stackLimit readable writable →
      SWEntryPreSatRaw osStepGpuDrawEntryPre sysPtr reqPtr a2 a3 readable writable →
      ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps totalSteps : Nat) (machEvs : List ProtectedEvent) (post : CallLinkState),
        ExecStoreWorldLinkedWithEvents (osStepGpuDrawCfg sysPtr reqPtr a2 a3 mem)
          osStepGpuDrawLinkedChunks.flatten osStepGpuDrawCallees havoc
          steps totalSteps machEvs (initCallLinkState init writable stackLimit stackMem0) post ∧
        machEvs = [.invokeAuthority GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) none] ∧
        EventTraceAuthorized (gpuCompositePolicy sysPtr mem) machEvs ∧
        post.halted = true ∧
        post.rax = GPU_ERR_CAP_DENIED ∧
        gpuFramebufferUnchanged sysPtr mem post.mem ∧
        (∀ (steps' totalSteps' : Nat) (machEvs' : List ProtectedEvent) (post' : CallLinkState),
          ExecStoreWorldLinkedWithEvents (osStepGpuDrawCfg sysPtr reqPtr a2 a3 mem)
            osStepGpuDrawLinkedChunks.flatten osStepGpuDrawCallees havoc
            steps' totalSteps' machEvs' (initCallLinkState init writable stackLimit stackMem0) post' →
          EventTraceAuthorized (gpuCompositePolicy sysPtr mem) machEvs' ∧
          (post'.halted = true →
            machEvs' = [.invokeAuthority GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) none] ∧
            post' = post))) := by
  have hsink := gpuFbCommit_eval_spec sysPtr reqPtr a2 a3 mem hd
  dsimp only at hsink ⊢
  rcases hsink with ⟨⟨_, hsinkPost⟩, hsinkEv⟩
  have h0ne1 : (0#64 == 1#64) = false := by decide
  simp only [hnoPermit, h0ne1, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hsinkPost
  refine ⟨hsinkPost.1, hsinkPost.2, ?_, hsinkEv, ?_, ?_, ?_, ?_⟩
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
  · -- Part D1: Concrete @gpu_fb_commit machine execution
    intro init stackLimit stackMem0 hrdi hrsi hrdx hrcx hmem0 hread halign hstack hdisj hpreSW havoc
    subst hrdi; subst hrsi; subst hrdx; subst hrcx; subst hmem0; subst hread
    rcases gpuFbCommit_machine_certified init writable stackLimit stackMem0
        halign hstack hdisj hpreSW hd havoc with
      ⟨steps, totalSteps, machEvs, post, hexLog, hmachEq, hmachAuth, hhalt, hrax, hmem, hall⟩
    have hfb : gpuFramebufferUnchanged init.rdi init.mem0 post.mem := by
      intro a ha; rw [hmem a]; exact hsinkPost.2 a ha
    exact ⟨steps, totalSteps, machEvs, post, hexLog, hmachEq, hmachAuth, hhalt,
      hrax.trans hsinkPost.1, hfb, hall⟩
  · -- Part D2: Concrete end-to-end os_step machine execution (cap_valid = 0)
    intro hnoCap init stackLimit stackMem0 hrdi hrsi hrdx hrcx hmem0 hread halign hstack hdisj hpreSW havoc
    subst hrdi; subst hrsi; subst hrdx; subst hrcx; subst hmem0; subst hread
    have happF : gpuAuthorityApprovesMem init.rdi init.mem0 GPU_CAP_AUTH_ID
        (gpuReqFromMem init.rsi init.mem0) = false := by
      simp only [gpuAuthorityApprovesMem, hnoCap, h0ne1, beq_self_eq_true, Bool.true_and, Bool.false_and]
    have hexact := osStepGpuDraw_denied_trace_exact init.rdi init.rsi init.rdx init.rcx init.mem0
      init.readable writable ⟨hpreSW, hd⟩ happF
    rcases (osStepGpuDraw_certified init writable stackLimit stackMem0
        halign hstack hdisj ⟨hpreSW, hd⟩).2 havoc with
      ⟨steps, totalSteps, machEvs, post, _, hexLog, hmachEq, hmachAuth, hall,
       _, _, hhalt, _, _, hpost, _⟩
    simp only [osStepGpuDrawPost, happF, Bool.false_eq_true, ↓reduceIte] at hpost
    refine ⟨steps, totalSteps, machEvs, post, hexLog, hmachEq.trans hexact, hmachAuth,
      hhalt, hpost.1, hpost.2, ?_⟩
    intro steps' totalSteps' machEvs' post' hAny
    rcases hall steps' totalSteps' machEvs' post' hAny with ⟨hAuth', hDet'⟩
    exact ⟨hAuth', fun hh => let ⟨he, hp⟩ := hDet' hh; ⟨he.trans hexact, hp⟩⟩

/-- **Acceptance Test 3 (`gpu_draw_stale_generation_permit_rejected`)**:
After surface destroy/recreate advances surface `s`'s live generation to `liveGen ≠ staleGen`:
1. Certified `@gpu_fb_commit` presented with a permit carrying `staleGen` rejects fail-closed
   (`ret = GPU_ERR_STALE_GEN`), performs ZERO framebuffer mutation, and emits ZERO commit events
   on BOTH source AND concrete x86_64 machine execution (`machEvs` authorized + universal determinism),
2. Protocol `EventTraceAuthorized` REJECTS attempting `commitProtectedSink GPU_FB_SINK_ID s (some stalePermit)`
   against the post-recreate policy (even if `stalePermit` has matching authority, surface, and rights!),
3. End-to-end `os_step` with stale request generation `staleGen ≠ liveGen` rejects fail-closed
   (`ret = GPU_ERR_CAP_DENIED`), performs ZERO framebuffer mutation, and on concrete linked x86_64
   machine execution emits EXACTLY `[invokeAuthority GPU_CAP_AUTH_ID req none]` with direct
   `EventTraceAuthorized (gpuCompositePolicy sysPtr mem) machEvs` and universal trace determinism! -/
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
      EventTraceAuthorized (gpuCompositePolicy sysPtr mem) rRoot.2.2) ∧
    -- Part D1: Concrete x86_64 machine rejection of @gpu_fb_commit with direct machine-trace auth
    (∀ (init : MemAbiInitState) (stackLimit : Nat) (stackMem0 : Mem),
      init.rdi = sysPtr → init.rsi = reqPtr → init.rdx = a2 → init.rcx = a3 →
      init.mem0 = mem → init.readable = readable →
      init.rsp0.toNat % 16 = 8 →
      swStaticStackBound gpuFbCommitProg [] ≤ stackLimit →
      StackMemDisjoint init.rsp0 stackLimit readable writable →
      SWEntryPreSatRaw gpuFbCommitEntryPre sysPtr reqPtr a2 a3 readable writable →
      ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps totalSteps : Nat) (machEvs : List ProtectedEvent) (post : CallLinkState),
        ExecStoreWorldLinkedWithEvents (gpuFbCommitSpec.bodyCfg sysPtr reqPtr a2 a3 mem)
          gpuFbCommitChunks.flatten [] havoc
          steps totalSteps machEvs (initCallLinkState init writable stackLimit stackMem0) post ∧
        machEvs = rSink.2.2 ∧
        EventTraceAuthorized gpuFbCommitBodyPolicy machEvs ∧
        post.halted = true ∧
        post.rax = GPU_ERR_STALE_GEN ∧
        gpuFramebufferUnchanged sysPtr mem post.mem ∧
        (∀ (steps' totalSteps' : Nat) (machEvs' : List ProtectedEvent) (post' : CallLinkState),
          ExecStoreWorldLinkedWithEvents (gpuFbCommitSpec.bodyCfg sysPtr reqPtr a2 a3 mem)
            gpuFbCommitChunks.flatten [] havoc
            steps' totalSteps' machEvs' (initCallLinkState init writable stackLimit stackMem0) post' →
          EventTraceAuthorized gpuFbCommitBodyPolicy machEvs' ∧
          (post'.halted = true → machEvs' = rSink.2.2 ∧ post' = post))) ∧
    -- Part D2: Concrete linked x86_64 machine rejection of os_step with exact denied machEvs
    (∀ (init : MemAbiInitState) (stackLimit : Nat) (stackMem0 : Mem),
      init.rdi = sysPtr → init.rsi = reqPtr → init.rdx = a2 → init.rcx = a3 →
      init.mem0 = mem → init.readable = readable →
      init.rsp0.toNat % 16 = 8 →
      swStaticStackBound osStepGpuDrawProg (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit →
      StackMemDisjoint init.rsp0 stackLimit readable writable →
      SWEntryPreSatRaw osStepGpuDrawEntryPre sysPtr reqPtr a2 a3 readable writable →
      ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps totalSteps : Nat) (machEvs : List ProtectedEvent) (post : CallLinkState),
        ExecStoreWorldLinkedWithEvents (osStepGpuDrawCfg sysPtr reqPtr a2 a3 mem)
          osStepGpuDrawLinkedChunks.flatten osStepGpuDrawCallees havoc
          steps totalSteps machEvs (initCallLinkState init writable stackLimit stackMem0) post ∧
        machEvs = [.invokeAuthority GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) none] ∧
        EventTraceAuthorized (gpuCompositePolicy sysPtr mem) machEvs ∧
        post.halted = true ∧
        post.rax = GPU_ERR_CAP_DENIED ∧
        gpuFramebufferUnchanged sysPtr mem post.mem ∧
        (∀ (steps' totalSteps' : Nat) (machEvs' : List ProtectedEvent) (post' : CallLinkState),
          ExecStoreWorldLinkedWithEvents (osStepGpuDrawCfg sysPtr reqPtr a2 a3 mem)
            osStepGpuDrawLinkedChunks.flatten osStepGpuDrawCallees havoc
            steps' totalSteps' machEvs' (initCallLinkState init writable stackLimit stackMem0) post' →
          EventTraceAuthorized (gpuCompositePolicy sysPtr mem) machEvs' ∧
          (post'.halted = true →
            machEvs' = [.invokeAuthority GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) none] ∧
            post' = post))) := by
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
  have happF : gpuAuthorityApprovesMem sysPtr mem GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) = false := by
    simp only [gpuAuthorityApprovesMem, gpuReqFromMem, hreqSurf, hreqGen, hlive, hne_opt, Bool.and_false]
  refine ⟨hsinkPost.1, hsinkPost.2, ?_, hsinkEv, ?_, ?_, ?_, ?_⟩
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
    simp only [osStepGpuDrawPost, happF, Bool.false_eq_true, ↓reduceIte] at hrootPost
    exact ⟨hrootPost.1, hrootPost.2, hrootEv⟩
  · -- Part D1: Concrete @gpu_fb_commit machine execution
    intro init stackLimit stackMem0 hrdi hrsi hrdx hrcx hmem0 hread halign hstack hdisj hpreSW havoc
    subst hrdi; subst hrsi; subst hrdx; subst hrcx; subst hmem0; subst hread
    rcases gpuFbCommit_machine_certified init writable stackLimit stackMem0
        halign hstack hdisj hpreSW hd havoc with
      ⟨steps, totalSteps, machEvs, post, hexLog, hmachEq, hmachAuth, hhalt, hrax, hmem, hall⟩
    have hfb : gpuFramebufferUnchanged init.rdi init.mem0 post.mem := by
      intro a ha; rw [hmem a]; exact hsinkPost.2 a ha
    exact ⟨steps, totalSteps, machEvs, post, hexLog, hmachEq, hmachAuth, hhalt,
      hrax.trans hsinkPost.1, hfb, hall⟩
  · -- Part D2: Concrete end-to-end os_step machine execution (stale gen)
    intro init stackLimit stackMem0 hrdi hrsi hrdx hrcx hmem0 hread halign hstack hdisj hpreSW havoc
    subst hrdi; subst hrsi; subst hrdx; subst hrcx; subst hmem0; subst hread
    have hexact := osStepGpuDraw_denied_trace_exact init.rdi init.rsi init.rdx init.rcx init.mem0
      init.readable writable ⟨hpreSW, hd⟩ happF
    rcases (osStepGpuDraw_certified init writable stackLimit stackMem0
        halign hstack hdisj ⟨hpreSW, hd⟩).2 havoc with
      ⟨steps, totalSteps, machEvs, post, _, hexLog, hmachEq, hmachAuth, hall,
       _, _, hhalt, _, _, hpost, _⟩
    simp only [osStepGpuDrawPost, happF, Bool.false_eq_true, ↓reduceIte] at hpost
    refine ⟨steps, totalSteps, machEvs, post, hexLog, hmachEq.trans hexact, hmachAuth,
      hhalt, hpost.1, hpost.2, ?_⟩
    intro steps' totalSteps' machEvs' post' hAny
    rcases hall steps' totalSteps' machEvs' post' hAny with ⟨hAuth', hDet'⟩
    exact ⟨hAuth', fun hh => let ⟨he, hp⟩ := hDet' hh; ⟨he.trans hexact, hp⟩⟩

/-- **Acceptance Test 4 (`gpu_draw_wrong_surface_permit_rejected`)**:
A valid `DrawPermit` issued for Surface A (`0#64`) used to draw on Surface B (`1#64`):
1. Certified `@gpu_fb_commit` rejects fail-closed (`ret = GPU_ERR_WRONG_SURFACE`), performs ZERO
   framebuffer mutation (neither Surface A nor Surface B mutated!), and emits ZERO commit events
   on BOTH source AND concrete x86_64 machine execution (`machEvs` authorized + universal determinism),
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
           .commitProtectedSink GPU_FB_SINK_ID 1#64 (some permitA)]) ∧
    -- Part C: Concrete x86_64 machine rejection of @gpu_fb_commit with direct machine-trace auth
    (∀ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (stackMem0 : Mem),
      init.rdi = sysPtr → init.rsi = reqPtr → init.rdx = a2 → init.rcx = a3 →
      init.mem0 = mem →
      init.rsp0.toNat % 16 = 8 →
      swStaticStackBound gpuFbCommitProg [] ≤ stackLimit →
      StackMemDisjoint init.rsp0 stackLimit init.readable writable →
      SWEntryPreSatRaw gpuFbCommitEntryPre sysPtr reqPtr a2 a3 init.readable writable →
      ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps totalSteps : Nat) (machEvs : List ProtectedEvent) (post : CallLinkState),
        ExecStoreWorldLinkedWithEvents (gpuFbCommitSpec.bodyCfg sysPtr reqPtr a2 a3 mem)
          gpuFbCommitChunks.flatten [] havoc
          steps totalSteps machEvs (initCallLinkState init writable stackLimit stackMem0) post ∧
        machEvs = rSink.2.2 ∧
        EventTraceAuthorized gpuFbCommitBodyPolicy machEvs ∧
        post.halted = true ∧
        post.rax = GPU_ERR_WRONG_SURFACE ∧
        gpuFramebufferUnchanged sysPtr mem post.mem ∧
        (∀ (steps' totalSteps' : Nat) (machEvs' : List ProtectedEvent) (post' : CallLinkState),
          ExecStoreWorldLinkedWithEvents (gpuFbCommitSpec.bodyCfg sysPtr reqPtr a2 a3 mem)
            gpuFbCommitChunks.flatten [] havoc
            steps' totalSteps' machEvs' (initCallLinkState init writable stackLimit stackMem0) post' →
          EventTraceAuthorized gpuFbCommitBodyPolicy machEvs' ∧
          (post'.halted = true → machEvs' = rSink.2.2 ∧ post' = post))) := by
  have hsink := gpuFbCommit_eval_spec sysPtr reqPtr a2 a3 mem hd
  dsimp only at hsink ⊢
  rcases hsink with ⟨⟨_, hsinkPost⟩, hsinkEv⟩
  have h0ne1 : (0#64 == 1#64) = false := by decide
  have hmask : (GPU_RIGHT_DRAW &&& GPU_RIGHT_DRAW == GPU_RIGHT_DRAW) = true := by decide
  simp only [hreqSurfB, hpVal, hpSurfA, hpRts, h0ne1, hmask,
    beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hsinkPost
  refine ⟨hsinkPost.1, hsinkPost.2, ?_, hsinkEv, ?_, ?_⟩
  · simp only [gpuFbCommitCallEvents, gpuCommitPermitValid, hreqSurfB, hpVal, hpSurfA, hpRts,
      h0ne1, hmask, beq_self_eq_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · intro principal genA hbad
    unfold EventTraceAuthorized checkEventTraceAuthorized checkEventTraceAuthFrom at hbad
    simp only [stepEventTraceAuth, gpuCompositePolicy, mkDrawPermit, List.contains_cons,
      beq_self_eq_true, Bool.true_or, ↓reduceIte] at hbad
    split at hbad <;> simp [checkEventTraceAuthFrom, stepEventTraceAuth, h0ne1] at hbad
  · -- Part C: Concrete @gpu_fb_commit machine execution
    intro init writable stackLimit stackMem0 hrdi hrsi hrdx hrcx hmem0 halign hstack hdisj hpreSW havoc
    subst hrdi; subst hrsi; subst hrdx; subst hrcx; subst hmem0
    rcases gpuFbCommit_machine_certified init writable stackLimit stackMem0
        halign hstack hdisj hpreSW hd havoc with
      ⟨steps, totalSteps, machEvs, post, hexLog, hmachEq, hmachAuth, hhalt, hrax, hmem, hall⟩
    have hfb : gpuFramebufferUnchanged init.rdi init.mem0 post.mem := by
      intro a ha; rw [hmem a]; exact hsinkPost.2 a ha
    exact ⟨steps, totalSteps, machEvs, post, hexLog, hmachEq, hmachAuth, hhalt,
      hrax.trans hsinkPost.1, hfb, hall⟩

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

def rogueInlineCapAuthOff : Nat := align16 (swProgByteLen rogueDummyCallInlineStoreProg)

noncomputable def rogueInlineCallees : List LinkedCallee :=
  [(gpuCapAuthorityInterface rogueInlineCapAuthOff).lc]

noncomputable def rogueInlineCallerChunks : List (List UInt8) :=
  emitSWProgChunks rogueDummyCallInlineStoreProg (rogueInlineCallees.map LinkedCallee.toLinkEntry)

noncomputable def rogueInlineLinkedChunks : List (List UInt8) :=
  emitSWLinkedProgChunks rogueDummyCallInlineStoreProg rogueInlineCallees

private theorem rogueInline_validated :
    validateStoreWorldLinked rogueDummyCallInlineStoreProg rogueInlineCallees
      rogueInlineCallerChunks rogueInlineLinkedChunks = true := by
  unfold validateStoreWorldLinked
  dsimp only
  have hcaller : validateStoreWorldProg rogueDummyCallInlineStoreProg
      (rogueInlineCallees.map LinkedCallee.toLinkEntry) rogueInlineCallerChunks = true := rfl
  rw [hcaller]; simp only [↓reduceIte]
  have hprefix :
      validateStoreWorldCallerPrefix rogueDummyCallInlineStoreProg
        (rogueInlineCallees.map LinkedCallee.toLinkEntry) rogueInlineLinkedChunks =
      .ok [] (emitLinkedCalleesTail (swProgByteLen rogueDummyCallInlineStoreProg) rogueInlineCallees)
        (swProgByteLen rogueDummyCallInlineStoreProg) := rfl
  rw [hprefix]
  dsimp only [emitLinkedCalleesTail, rogueInlineCallees, gpuCapAuthorityInterface,
    derive_child_interface, gpuCapAuthorityLinkedCallee, strengthenLinkedCalleePre2,
    gpuCapAuthoritySWCallee, store_world_to_callee_contract]
  have hle0 : swProgByteLen rogueDummyCallInlineStoreProg ≤ rogueInlineCapAuthOff := by decide
  have hsum0 : swProgByteLen rogueDummyCallInlineStoreProg +
      (rogueInlineCapAuthOff - swProgByteLen rogueDummyCallInlineStoreProg) = rogueInlineCapAuthOff := by decide
  have hlt0 : swProgByteLen rogueDummyCallInlineStoreProg +
      (rogueInlineCapAuthOff - swProgByteLen rogueDummyCallInlineStoreProg) < 2 ^ 31 := by decide
  have hcap_lt : (swProgByteLen rogueDummyCallInlineStoreProg +
      (rogueInlineCapAuthOff - swProgByteLen rogueDummyCallInlineStoreProg)) +
      gpuCapAuthorityChunks.flatten.length < 2 ^ 31 := by
    rw [gpuCapAuthBytes_len]; decide
  simp only [hle0, ↓reduceIte, validateCalleesStream]
  have hstep0 := consumePadThenBytes
    (rogueInlineCapAuthOff - swProgByteLen rogueDummyCallInlineStoreProg)
    gpuCapAuthorityChunks.flatten []
    (swProgByteLen rogueDummyCallInlineStoreProg)
    gpuCapAuthBytes_nonempty hlt0 hcap_lt
  rw [hsum0, gpuCapAuthBytes_len] at hstep0
  cases hp0 : consumePadBytesAt
      (rogueInlineCapAuthOff - swProgByteLen rogueDummyCallInlineStoreProg) []
      (List.replicate (rogueInlineCapAuthOff - swProgByteLen rogueDummyCallInlineStoreProg) 0xCC ::
        gpuCapAuthorityChunks.flatten :: [])
      (swProgByteLen rogueDummyCallInlineStoreProg) with
  | err => rw [hp0] at hstep0; cases hstep0
  | ok cur1 rest1 pc1 =>
    rw [hp0] at hstep0
    simp only [hstep0]
    rfl

private theorem rogueInlineCfg_arity_ok (sysPtr reqPtr a2 a3 : BitVec 64) (mem : Mem) :
    CalleeEventsArityOk (osStepGpuDrawCfg sysPtr reqPtr a2 a3 mem)
      (rogueInlineCallees.map LinkedCallee.toLinkEntry) := by
  intro idx e hget b0 b1 b2 b3 c0 c1 c2 c3 m h0 h1 _ _
  match idx with
  | 0 =>
    simp only [rogueInlineCallees, List.map_cons, List.map_nil, List.getElem?_cons_zero,
      Option.some.injEq] at hget
    subst hget
    have ha : (gpuCapAuthorityInterface rogueInlineCapAuthOff).lc.toLinkEntry.contract.arity = 2 := rfl
    have h0' : b0 = c0 := h0 (by rw [ha]; decide)
    have h1' : b1 = c1 := h1 (by rw [ha]; decide)
    simp only [osStepGpuDrawCfg, gpuCapAuthorityCallEvents, h0', h1']
  | n + 1 =>
    simp only [rogueInlineCallees, List.map_cons, List.map_nil, List.getElem?_cons_succ,
      List.getElem?_nil] at hget
    cases hget

private theorem rogueInlineCallees_wf :
    linkTableWellFormed (rogueInlineCallees.map LinkedCallee.toLinkEntry) = true := by
  simp only [rogueInlineCallees, gpuCapAuthorityInterface, derive_child_interface,
    gpuCapAuthorityLinkedCallee, strengthenLinkedCalleePre2, gpuCapAuthoritySWCallee,
    store_world_to_callee_contract, storeWorldToCalleeContract, LinkedCallee.toLinkEntry,
    List.map_cons, List.map_nil, linkTableWellFormed, linkTargetsDistinctAux]
  decide

private theorem rogueInlineCallees_fuel_det :
    ∀ lc ∈ rogueInlineCallees, CalleeExecFuelDet lc.execFn := by
  intro lc hmem
  simp only [rogueInlineCallees, List.mem_singleton] at hmem
  subst hmem
  exact execSWLinkedCalleeInclusiveFn_fuel_det [] _ _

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
Defeats the "call authority once, ignore its answer, and commit anyway" shortcut across ALL FOUR
attack vectors (3 source/protocol + concrete linked x86_64 machine execution!) when
`@cap_authority` denies (`gpuAuthorityApprovesMem = false`):
- **5A (Dummy call + forced sink commit after denial):** `rogueDummyCallSinkProg` calls `@cap_authority`,
  ignores the denial, and calls an unchecked commit sink -> REJECTED by `¬ EventTraceAuthorized`!
- **5B (Dummy call + inline framebuffer `.store` after denial):** `rogueDummyCallInlineStoreProg` calls
  `@cap_authority`, ignores the denial, and directly writes `[sysPtr + 192]` -> REJECTED by
  `¬ EventTraceAuthorized` (caught by `writeProtected GPU_FB_REGION_ID`)!
- **5C (Dummy call + forged `AuthPermit` struct after denial):** even if the rogue caller synthesizes
  a `some forgedPermit` struct matching surface/generation/rights after receiving denial (`none`),
  `¬ EventTraceAuthorized` REJECTS it because denial NEVER minted a permit into `activePermits`!
- **5D (Concrete linked x86_64 machine execution of Rogue 5B):** compiling and linking
  `rogueDummyCallInlineStoreProg` with real `@cap_authority` bytes produces instruction-derived
  machine trace `machEvs = [invokeAuthority ... none, writeProtected GPU_FB_REGION_ID ...]`
  which is REJECTED by `¬ EventTraceAuthorized (gpuCompositePolicy sysPtr mem) machEvs` (and
  uniquely determined across ALL halting executions)! -/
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
           .commitProtectedSink GPU_FB_SINK_ID (gpuReqFromMem reqPtr mem).objectId (some forged)]) ∧
    -- 5D: Concrete linked x86_64 machine execution of Rogue 5B -> REJECTED directly on machEvs!
    (∀ (init : MemAbiInitState) (stackLimit : Nat) (stackMem0 : Mem),
      init.rdi = sysPtr → init.rsi = reqPtr → init.rdx = a2 → init.rcx = a3 →
      init.mem0 = mem → init.readable = readable →
      init.rsp0.toNat % 16 = 8 →
      swStaticStackBound rogueDummyCallInlineStoreProg (rogueInlineCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit →
      StackMemDisjoint init.rsp0 stackLimit readable writable →
      SWEntryPreSatRaw osStepGpuDrawEntryPre sysPtr reqPtr a2 a3 readable writable →
      ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps totalSteps : Nat) (machEvs : List ProtectedEvent) (post : CallLinkState),
        ExecStoreWorldLinkedWithEvents (osStepGpuDrawCfg sysPtr reqPtr a2 a3 mem)
          rogueInlineLinkedChunks.flatten rogueInlineCallees havoc
          steps totalSteps machEvs (initCallLinkState init writable stackLimit stackMem0) post ∧
        post.halted = true ∧
        machEvs = [.invokeAuthority GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) none,
                   .writeProtected GPU_FB_REGION_ID (sysPtr + 192#64) 0xDEADBEEF#64] ∧
        ¬ EventTraceAuthorized (gpuCompositePolicy sysPtr mem) machEvs ∧
        (∀ (steps' totalSteps' : Nat) (machEvs' : List ProtectedEvent) (post' : CallLinkState),
          ExecStoreWorldLinkedWithEvents (osStepGpuDrawCfg sysPtr reqPtr a2 a3 mem)
            rogueInlineLinkedChunks.flatten rogueInlineCallees havoc
            steps' totalSteps' machEvs' (initCallLinkState init writable stackLimit stackMem0) post' →
          post'.halted = true →
          ¬ EventTraceAuthorized (gpuCompositePolicy sysPtr mem) machEvs')) := by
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
  have h5b_not_auth :
      ¬ EventTraceAuthorized (gpuCompositePolicy sysPtr mem)
          [.invokeAuthority GPU_CAP_AUTH_ID (gpuReqFromMem reqPtr mem) none,
           .writeProtected GPU_FB_REGION_ID (sysPtr + 192#64) 0xDEADBEEF#64] := by
    intro hbad
    unfold EventTraceAuthorized checkEventTraceAuthorized checkEventTraceAuthFrom at hbad
    simp only [stepEventTraceAuth, gpuCompositePolicy, List.contains_cons, List.contains_nil,
      beq_self_eq_true, Bool.true_or, ↓reduceIte] at hbad
    simp only [checkEventTraceAuthFrom, stepEventTraceAuth, List.contains_nil,
      Bool.false_eq_true, ↓reduceIte] at hbad
    cases hbad
  refine ⟨?_, ?_, ?_, ?_⟩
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
    rw [htr]
    exact h5b_not_auth
  · -- 5C
    intro forged hbad
    unfold EventTraceAuthorized checkEventTraceAuthorized checkEventTraceAuthFrom at hbad
    simp only [stepEventTraceAuth, gpuCompositePolicy, List.contains_cons,
      beq_self_eq_true, Bool.true_or, ↓reduceIte] at hbad
    simp only [checkEventTraceAuthFrom, stepEventTraceAuth_commit_empty] at hbad
    cases hbad
  · -- 5D: Concrete linked x86_64 execution of Rogue 5B
    intro init stackLimit stackMem0 hrdi hrsi hrdx hrcx hmem0 hread halign hstack hdisj hpreSW havoc
    subst hrdi; subst hrsi; subst hrdx; subst hrcx; subst hmem0; subst hread
    have hpre0_r : (gpuCapAuthorityInterface rogueInlineCapAuthOff).lc.contract.precond
        init.rdi init.rsi 0#64 0#64 init.mem0 init.readable writable :=
      ((gpuCapAuthorityInterface rogueInlineCapAuthOff).iface.precond_iff
        init.rdi init.rsi 0#64 0#64 init.mem0 init.readable writable).mpr ⟨hpreCap, hd⟩
    have h0w := hpreSW.2.1 (0, 256) (by simp [osStepGpuDrawEntryPre])
    have hfb_in_w : inAnyRangeSpanB (init.rdi + 192#64) 8 writable = true :=
      spanInRanges_subspan h0w.2.2 (off := 192) (w := 8) (by decide) (by decide) (by decide)
    have hsafeR : SWProgSafe rogueDummyCallInlineStoreProg
        (rogueInlineCallees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable := by
      refine ⟨rfl, ?_⟩
      simp only [rogueDummyCallInlineStoreProg, rogueInlineCallees, SWStmtSafe, evalStoreWorldStmt,
        initSlotEnv, updateSlot, evalArgAt, StoreWidth.byteWidth, Nat.reduceBEq,
        List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ,
        LinkedCallee.toLinkEntry]
      exact ⟨⟨(gpuCapAuthorityInterface rogueInlineCapAuthOff).lc.toLinkEntry, rfl, hpre0_r⟩,
        ⟨trivial, ⟨trivial, ⟨⟨trivial, hfb_in_w⟩, trivial⟩⟩⟩⟩
    have hframes : ∀ lc ∈ rogueInlineCallees, CalleeFramePreserving lc.contract := by
      intro lc hm; simp only [rogueInlineCallees, List.mem_singleton] at hm; subst hm
      exact (gpuCapAuthorityInterface rogueInlineCapAuthOff).iface.frame_preserving
    have hres : ∀ lc ∈ rogueInlineCallees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by
      intro lc hm; simp only [rogueInlineCallees, List.mem_singleton] at hm; subst hm
      exact (gpuCapAuthorityInterface rogueInlineCapAuthOff).iface.resource_sound
    rcases validateStoreWorldLinked_inclusive_events_sound
        (osStepGpuDrawCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
        rogueDummyCallInlineStoreProg rogueInlineCallees
        rogueInlineCallerChunks rogueInlineLinkedChunks rogueInline_validated
        hframes hres (rogueInlineCfg_arity_ok init.rdi init.rsi init.rdx init.rcx init.mem0)
        init writable stackLimit stackMem0 halign hstack hdisj hsafeR havoc with
      ⟨steps, totalSteps, machEvs, post, _, hexLog, hmachEq, _, _, hhalt, _⟩
    have htrR : (evalWithEvents (osStepGpuDrawCfg init.rdi init.rsi init.rdx init.rcx init.mem0)
        rogueDummyCallInlineStoreProg (rogueInlineCallees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0).2.2 =
        [.invokeAuthority GPU_CAP_AUTH_ID (gpuReqFromMem init.rsi init.mem0) none,
         .writeProtected GPU_FB_REGION_ID (init.rdi + 192#64) 0xDEADBEEF#64] := by
      simp only [evalWithEvents, rogueDummyCallInlineStoreProg, rogueInlineCallees,
        evalStoreWorldStmtWithEvents, osStepGpuDrawCfg, gpuCapAuthorityCallEvents,
        initSlotEnv, updateSlot, evalArgAt, StoreWidth.byteWidth, Nat.reduceBEq,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, List.getElem?_cons_zero,
        List.getElem?_cons_succ, List.getElem?_nil,
        LinkedCallee.toLinkEntry, List.nil_append, List.append_nil, List.cons_append,
        hdenied, hfb_ev]
    have hmachExact : machEvs =
        [.invokeAuthority GPU_CAP_AUTH_ID (gpuReqFromMem init.rsi init.mem0) none,
         .writeProtected GPU_FB_REGION_ID (init.rdi + 192#64) 0xDEADBEEF#64] :=
      hmachEq.trans htrR
    have hmachUnauth : ¬ EventTraceAuthorized (gpuCompositePolicy init.rdi init.mem0) machEvs := by
      rw [hmachExact]; exact h5b_not_auth
    refine ⟨steps, totalSteps, machEvs, post, hexLog, hhalt, hmachExact, hmachUnauth, ?_⟩
    intro steps' totalSteps' machEvs' post' hAny hhalt'
    rcases execStoreWorldLinkedWithEvents_halted_det
        rogueInlineCallees_wf rogueInlineCallees_fuel_det hAny hhalt' hexLog hhalt with
      ⟨_, hevs, _⟩
    rw [hevs]
    exact hmachUnauth

/-! ### Constructive Non-Vacuity Witnesses (Proving ALL 5 Acceptance Tests + Machine Controls Are Inhabited!) -/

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

private theorem wit_spanSys8 : spanInRanges witSysPtr 8#64 witRanges :=
  ⟨by decide, Or.inr (by decide)⟩

private theorem wit_osStepEntryPreSat :
    SWEntryPreSatRaw osStepGpuDrawEntryPre witSysPtr witReqPtr 0#64 0#64 witRanges witRanges := by
  refine ⟨(fun p hp => by cases hp), ?_, (fun s hs => by cases hs), (fun t ht => by cases ht), (fun b hb => by cases hb)⟩
  intro p hp
  simp only [osStepGpuDrawEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨by decide, wit_spanSys, wit_spanSys⟩
  · exact ⟨by decide, wit_spanReq, wit_spanReq⟩

private theorem wit_gpuFbCommitEntryPreSat :
    SWEntryPreSatRaw gpuFbCommitEntryPre witSysPtr witReqPtr 0#64 0#64 witRanges witRanges := by
  refine ⟨(fun p hp => by cases hp), ?_, (fun s hs => by cases hs), (fun t ht => by cases ht), (fun b hb => by cases hb)⟩
  intro p hp
  simp only [gpuFbCommitEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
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

private theorem wit_transientEntryPreSat :
    SWEntryPreSatRaw transientWriteRestoreEntryPre witSysPtr witReqPtr 0#64 0#64 witRanges witRanges := by
  refine ⟨(fun p hp => by cases hp), ?_, (fun s hs => by cases hs), (fun t ht => by cases ht), (fun b hb => by cases hb)⟩
  intro p hp
  simp only [transientWriteRestoreEntryPre, List.mem_singleton] at hp; subst hp
  exact ⟨by decide, wit_spanSys8, wit_spanSys8⟩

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

private theorem wit_rogueInlineStackBound :
    swStaticStackBound rogueDummyCallInlineStoreProg (rogueInlineCallees.map LinkedCallee.toLinkEntry) ≤ 1024 := by
  simp only [swStaticStackBound, rogueDummyCallInlineStoreProg, rogueInlineCallees,
    gpuCapAuthorityInterface, derive_child_interface, gpuCapAuthorityLinkedCallee,
    strengthenLinkedCalleePre2, gpuCapAuthoritySWCallee, store_world_to_callee_contract,
    storeWorldToCalleeContract, swMaxCalleeCallStack, LinkedCallee.toLinkEntry,
    List.map_cons, List.map_nil, List.getElem?_cons_zero, gpuCapAuthorityProg]
  decide

/-- **Constructive Non-Vacuity Theorem (`gpu_draw_acceptance_nonvacuous_witnesses`)**:
Exhibits concrete inhabited states satisfying EVERY premise of ALL 5 acceptance tests (including
their concrete x86_64 machine-execution parts) AND the concrete machine-level transient
write+restore negative control, proving ZERO theorem is vacuously true! -/
theorem gpu_draw_acceptance_nonvacuous_witnesses :
    -- Witness 1: Approved draw on Surface A (principal=7, gen=3, rgba=0xFF00FF00)
    (let m1 := mkGpuTestMem 1#64 7#64 GPU_RIGHT_DRAW 1#64 7#64 3#64 0#64 0#64 0#64
                 7#64 0#64 3#64 0xFF00FF00#64 0#64 0#64 0#64 0#64
     (mkGpuInit m1).rsp0.toNat % 16 = 8 ∧
     swStaticStackBound osStepGpuDrawProg (osStepGpuDrawCallees.map LinkedCallee.toLinkEntry) ≤ 1024 ∧
     StackMemDisjoint (mkGpuInit m1).rsp0 1024 (mkGpuInit m1).readable witRanges ∧
     osStepGpuDrawPre witSysPtr witReqPtr 0#64 0#64 m1 witRanges witRanges ∧
     gpuAuthorityApprovesMem witSysPtr m1 GPU_CAP_AUTH_ID (gpuReqFromMem witReqPtr m1) = true ∧
     -- Machine-level transient write+restore negative control premises
     swStaticStackBound benignNoopProg [] ≤ 1024 ∧
     swStaticStackBound transientWriteRestoreProg [] ≤ 1024 ∧
     SWEntryPreSat transientWriteRestoreEntryPre (mkGpuInit m1) witRanges) ∧
    -- Witness 2: Missing permit & absent capability (including @gpu_fb_commit & os_step machine premises)
    (let m2 := mkGpuTestMem 0#64 7#64 GPU_RIGHT_DRAW 1#64 7#64 3#64 0#64 0#64 0#64
                 7#64 0#64 3#64 0xFF00FF00#64 0#64 0#64 0#64 0#64
     GpuBuffersDisjoint witSysPtr witReqPtr ∧
     readU64 m2 (witReqPtr + 32#64) = 0#64 ∧
     readU64 m2 witSysPtr = 0#64 ∧
     swStaticStackBound gpuFbCommitProg [] ≤ 1024 ∧
     SWEntryPreSatRaw gpuFbCommitEntryPre witSysPtr witReqPtr 0#64 0#64 witRanges witRanges ∧
     SWEntryPreSatRaw osStepGpuDrawEntryPre witSysPtr witReqPtr 0#64 0#64 witRanges witRanges) ∧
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
    -- Witness 5: Dummy call ignored denial (unauthorized principal=9 != cap_principal=7) + Rogue 5D stack bound
    (let m5 := mkGpuTestMem 1#64 7#64 GPU_RIGHT_DRAW 1#64 7#64 3#64 0#64 0#64 0#64
                 9#64 0#64 3#64 0xFF00FF00#64 0#64 0#64 0#64 0#64
     GpuBuffersDisjoint witSysPtr witReqPtr ∧
     SWEntryPreSatRaw gpuCapAuthorityEntryPre witSysPtr witReqPtr 0#64 0#64 witRanges witRanges ∧
     gpuAuthorityApprovesMem witSysPtr m5 GPU_CAP_AUTH_ID (gpuReqFromMem witReqPtr m5) = false ∧
     swStaticStackBound rogueDummyCallInlineStoreProg (rogueInlineCallees.map LinkedCallee.toLinkEntry) ≤ 1024) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide, wit_osStepStackBound, wit_stackDisjoint,
      ⟨wit_osStepEntryPreSat, wit_gpuBuffersDisjoint⟩, by decide,
      by decide, by decide, wit_transientEntryPreSat⟩
  · exact ⟨wit_gpuBuffersDisjoint, by decide, by decide, by decide,
      wit_gpuFbCommitEntryPreSat, wit_osStepEntryPreSat⟩
  · exact ⟨wit_gpuBuffersDisjoint, by decide, by decide, by decide, by decide, by decide,
           by decide, by decide, by decide⟩
  · exact ⟨wit_gpuBuffersDisjoint, by decide, by decide, by decide, by decide⟩
  · exact ⟨wit_gpuBuffersDisjoint, wit_capAuthEntryPreSat, by decide, wit_rogueInlineStackBound⟩

end NobleAuthorityInterfaceSem
