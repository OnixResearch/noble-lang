/-
# Compositional Leakage Contracts & Constant-Time Composition (`NobleLeakageContract`)

Pure Lean 4.35 formal proof (`0 sorryAx`, `0` native `bv_decide`/`native_decide` axioms —
strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`, strict 8 MiB `nanoda_bin` +
`con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`) closing Step 5A's
compositional leakage-contract requirement on top of `NobleCtComposition`:

1. **Secrecy Lattice & Named Observer Model (`SecrecyLabel`, `ObserverModel`,
   `DeclassificationPolicy`):**
   - `SecrecyLabel ::= Public | Secret` with 2-point security order (`Public ≤ Public`,
     `Public ≤ Secret`, `Secret ≤ Secret`, `¬ (Secret ≤ Public)`).
   - `ObserverModel`: named microarchitectural leakage observer recording instruction fetch PC,
     branch outcomes, memory access addresses, and callee sub-traces — directly matching
     `NobleCtLeakageByteSem.CtLeakEvent` and `NobleCtComposition.lean`.
   - `DeclassificationPolicy`: explicit, opt-in allowlist of declassified argument indices and
     verdict branch PCs (default: empty = zero declassification).
2. **Callee Leakage Contracts & Fail-Closed Call-Site Compatibility (`CalleeLeakageContract`,
   `CallerArgSecrecy`, `callSiteCompatible`):**
   - `CalleeLeakageContract` carries `observerModelName`, `arity`, `paramSecrecy`, public-input
     equivalence `pubEq`, output secrecy labels (`retSecrecy`, `outMemSecrecy`), and
     `permittedDeclass`.
   - `callSiteCompatible : CallerArgSecrecy → CalleeLeakageContract → Bool` REQUIRES:
     - exact `ObserverModel` name match,
     - `arity ≤ 4`,
     - NO caller argument labeled `Secret` is passed to a callee parameter declared `Public`
       unless explicitly authorized by BOTH the caller's declassification policy AND the
       callee's `permittedDeclass` (so a producer CANNOT evade a caller's secrecy requirement
       by declaring all parameters `Public` or unilaterally declaring declassification!),
     - callee output secrecy labels (`retSecrecy`, `outMemSecrecy`) do not exceed the caller's
       expected output secrecy labels.
3. **Compositional Soundness (`composed_leakage_sound`):**
   - If a checked caller (`c : CtSite`) and all its callees satisfy their `CalleeLeakageContract`
     under the same `ObserverModel` and `callSiteCompatible = true` at every reachable call site,
     then any two halting runs with equal public inputs produce identical step counts and
     identical complete leakage observations (`tr = ur` and `obs.observeTrace tr = obs.observeTrace ur`).
4. **Two Fail-Closed Negative Control Theorems:**
   - `neg_secret_to_public_callee_arg_rejected`: passing a `Secret` caller argument into a
     callee parameter declared `Public` (even if the producer declares every parameter `Public`
     and opens `permittedDeclass`) yields `callSiteCompatible = false`.
   - `neg_differing_callee_trace_breaks_composition`: a callee whose leakage observation differs
     on public-equivalent inputs refutes `CalleeLeakageContractHolds`, refutes `CtSite.Contracts`,
     and breaks composed caller trace equality (`tr ≠ ur`), with a concrete two-run witness.
-/

import NobleCtComposition

set_option autoImplicit false

namespace NobleLeakageContract

open NobleMemSem (Mem MemRange)
open X86_64MemSem (MemAbiInitState MemAbiPostState)
open X86_64CallLinkSem (StackMemDisjoint)
open X86_64RegAllocSem (Gpr applyRel32)
open X86_64RegAllocLinkedSem (LinkedX86Inst RALinkedState RALinkedCallee RAHavoc
  CalleeInterfaceHolds decodeLinkedAt)
open NobleCtLeakageByteSem (CtLeakEvent instLeakEvents)
open NobleWholeProtocolCryptoByteProof (CtTaint CtTaintAgree CtSite mkCallChildInit
  StepRALinkedCtLogged ExecRALinkedCtLogged checkCtCfg_sound
  differing_child_trace_refuses_composition)

/-! ============================================================================
    SECTION 1: Secrecy Lattice, Named Observer Model & Declassification Policy
    ============================================================================ -/

/-- Two-point information-flow secrecy lattice (`Public` = Low, `Secret` = High). -/
inductive SecrecyLabel where
  | Public
  | Secret
  deriving DecidableEq, Repr

/-- Lattice ordering `l1 ≤ l2` (`Public ≤ Public`, `Public ≤ Secret`, `Secret ≤ Secret`;
`Secret ≤ Public` is forbidden without explicit declassification). -/
def SecrecyLabel.le : SecrecyLabel → SecrecyLabel → Bool
  | .Public, _       => true
  | .Secret, .Secret => true
  | .Secret, .Public => false

/-- Named microarchitectural leakage observer model matching `NobleCtComposition.lean`:
records instruction fetch PCs, branch outcomes, memory access addresses, and callee traces. -/
structure ObserverModel where
  name               : String
  observeFetchPc     : Bool := true
  observeBranch      : Bool := true
  observeMemAddr     : Bool := true
  observeCalleeTrace : Bool := true
  calleeTrace        : RALinkedCallee → MemAbiInitState → List CtLeakEvent

/-- Canonical full constant-time observer model name (`fetchPc` + `branch` + `memAddr` + `calleeTrace`). -/
def fullCtObserverName : String := "noble-x86_64-ct-pc-branch-memaddr-callee/v1"

/-- Project a single `CtLeakEvent` under an `ObserverModel`. -/
def ObserverModel.observeEvent (obs : ObserverModel) (ev : CtLeakEvent) : Option CtLeakEvent :=
  match ev with
  | .fetchPc _    => if obs.observeFetchPc then some ev else none
  | .branch _ _   => if obs.observeBranch  then some ev else none
  | .memLoad _ _  => if obs.observeMemAddr then some ev else none
  | .memStore _ _ => if obs.observeMemAddr then some ev else none

/-- Project a complete leakage trace under an `ObserverModel`. -/
def ObserverModel.observeTrace (obs : ObserverModel) (tr : List CtLeakEvent) : List CtLeakEvent :=
  tr.filterMap obs.observeEvent

/-- Construct the canonical full observer model recording all 4 observation channels verbatim. -/
def mkFullCtObserver (calleeTrace : RALinkedCallee → MemAbiInitState → List CtLeakEvent) :
    ObserverModel where
  name := fullCtObserverName
  observeFetchPc := true
  observeBranch := true
  observeMemAddr := true
  observeCalleeTrace := true
  calleeTrace := calleeTrace

/-- Under a full observer model (`observeFetchPc = observeBranch = observeMemAddr = true`),
`observeTrace` is the exact identity on complete `CtLeakEvent` traces. -/
theorem observeTrace_full_eq_id (obs : ObserverModel)
    (hpc : obs.observeFetchPc = true)
    (hbr : obs.observeBranch = true)
    (hmem : obs.observeMemAddr = true)
    (tr : List CtLeakEvent) :
    obs.observeTrace tr = tr := by
  induction tr with
  | nil => rfl
  | cons ev rest ih =>
    unfold ObserverModel.observeTrace at ih ⊢
    cases ev <;> simp [ObserverModel.observeEvent, hpc, hbr, hmem, ih]

/-- Explicit, opt-in declassification policy naming any argument positions authorized to cross
`Secret → Public` and any branch PCs authorized to disclose a single public verdict bit
(matching `CtSite.verdictPcs` in `NobleCtComposition.lean`). Default: ZERO declassification. -/
structure DeclassificationPolicy where
  declassifiedArgIndices : List Nat := []
  verdictPcs             : List Nat := []
  deriving DecidableEq, Repr

/-- Default strict zero-declassification policy. -/
def DeclassificationPolicy.none : DeclassificationPolicy := {}

/-- Decidable check whether argument index `idx` is explicitly permitted to declassify. -/
def DeclassificationPolicy.isArgDeclassified (p : DeclassificationPolicy) (idx : Nat) : Bool :=
  p.declassifiedArgIndices.contains idx

/-! ============================================================================
    SECTION 2: Callee Leakage Contracts & Fail-Closed Call-Site Compatibility
    ============================================================================ -/

/-- Map System V AMD64 argument index `0..3` to its architectural register (`rdi, rsi, rdx, rcx`). -/
def argIndexGpr : Nat → Gpr
  | 0 => .rdi
  | 1 => .rsi
  | 2 => .rdx
  | _ => .rcx

/-- Extract the `i`-th System V AMD64 argument value from `MemAbiInitState`. -/
def abiArgAt (s : MemAbiInitState) : Nat → BitVec 64
  | 0 => s.rdi
  | 1 => s.rsi
  | 2 => s.rdx
  | _ => s.rcx

/-- Compositional leakage contract for a linked callee under a named `ObserverModel`:
- `observerModelName`: exact observer model under which the contract was proved,
- `arity`: number of System V AMD64 scalar arguments (`≤ 4`),
- `paramSecrecy`: declared secrecy label (`Public` | `Secret`) for each parameter `0..3`,
- `retSecrecy` / `outMemSecrecy`: output secrecy labels of `rax` and written heap memory,
- `permittedDeclass`: explicit callee-side declassification policy,
- `extraPubMemEq`: optional public-memory agreement predicate (default: `True`, i.e., register-only
  public equivalence),
- `pubEq`: canonical public-input equivalence relation requiring equal `rsp0`, equal `retAddr`,
  agreement on EVERY parameter `i < arity` labeled `Public`, and `extraPubMemEq`. -/
structure CalleeLeakageContract where
  observerModelName : String
  arity             : Nat
  paramSecrecy      : Nat → SecrecyLabel
  retSecrecy        : SecrecyLabel
  outMemSecrecy     : SecrecyLabel
  permittedDeclass  : DeclassificationPolicy := DeclassificationPolicy.none
  extraPubMemEq     : MemAbiInitState → MemAbiInitState → Prop := fun _ _ => True

/-- Public-input equivalence (`pubEq`) induced by a `CalleeLeakageContract`:
two callee entry states are public-equivalent iff their stack pointers & return addresses agree,
every parameter `i < arity` declared `Public` agrees, and `extraPubMemEq` holds. -/
def CalleeLeakageContract.pubEq (c : CalleeLeakageContract) (s1 s2 : MemAbiInitState) : Prop :=
  s1.rsp0 = s2.rsp0 ∧
  s1.retAddr = s2.retAddr ∧
  (∀ i : Nat, i < c.arity → c.paramSecrecy i = .Public → abiArgAt s1 i = abiArgAt s2 i) ∧
  c.extraPubMemEq s1 s2

/-- Caller-side argument secrecy and output expectations at a specific call site:
- `observerModelName`: observer model enforced by the caller,
- `argSecrecy`: secrecy label (`Public` | `Secret`) of each caller argument `0..3` at the call site,
- `callerDeclass`: caller-side explicit declassification authorization (default: ZERO declassification!),
- `expectedRetSecrecy` / `expectedOutMemSecrecy`: caller's maximum tolerated secrecy for return
  value / written memory (`Secret` tolerates anything; `Public` requires callee output `Public`). -/
structure CallerArgSecrecy where
  observerModelName     : String
  argSecrecy            : Nat → SecrecyLabel
  callerDeclass         : DeclassificationPolicy := DeclassificationPolicy.none
  expectedRetSecrecy    : SecrecyLabel := .Secret
  expectedOutMemSecrecy : SecrecyLabel := .Secret

/-- Derive `CallerArgSecrecy` directly from `NobleCtComposition`'s bitmask taint `t : CtTaint`
at a call site (registers marked `t.regPub r = true` are `Public`; all others are `Secret`). -/
def callerArgSecrecyFromTaint (obsName : String) (t : CtTaint)
    (callerDeclass : DeclassificationPolicy := DeclassificationPolicy.none)
    (expectedRet : SecrecyLabel := .Secret)
    (expectedOutMem : SecrecyLabel := .Secret) : CallerArgSecrecy where
  observerModelName := obsName
  argSecrecy := fun i => if t.regPub (argIndexGpr i) then .Public else .Secret
  callerDeclass := callerDeclass
  expectedRetSecrecy := expectedRet
  expectedOutMemSecrecy := expectedOutMem

/-- Single-argument compatibility check at index `i`:
- If caller argument `i` is `Public`: always compatible (whether callee treats it as `Public` or `Secret`).
- If caller argument `i` is `Secret` and callee parameter `i` is `Secret`: compatible (callee does
  not depend on `i` for leakage!).
- If caller argument `i` is `Secret` and callee parameter `i` is `Public`: FORBIDDEN (`false`)
  UNLESS explicitly authorized by BOTH `caller.callerDeclass` AND `callee.permittedDeclass`!
  This prevents a hostile/buggy callee producer from evading a caller's secrecy requirement by
  declaring every parameter `Public` (or unilaterally enabling `permittedDeclass`)! -/
def argSlotCompatible (caller : CallerArgSecrecy) (callee : CalleeLeakageContract) (i : Nat) : Bool :=
  if i < callee.arity then
    match caller.argSecrecy i, callee.paramSecrecy i with
    | .Public, _       => true
    | .Secret, .Secret => true
    | .Secret, .Public =>
      caller.callerDeclass.isArgDeclassified i && callee.permittedDeclass.isArgDeclassified i
  else true

/-- **Fail-Closed Call-Site Compatibility Predicate (`callSiteCompatible`)**:
Checks ALL four security boundary conditions at a call site:
1. Exact same named `ObserverModel` (`caller.observerModelName == callee.observerModelName`),
2. Bounded System V AMD64 arity (`callee.arity ≤ 4`),
3. Every argument slot `0, 1, 2, 3` satisfies `argSlotCompatible` (rejecting any unapproved
   `Secret → Public` downgrade, including hostile "declare everything `Public`" producers!),
4. Callee output secrecy labels (`retSecrecy`, `outMemSecrecy`) do not violate caller's
   expected output secrecy labels (`SecrecyLabel.le`). -/
def callSiteCompatible (caller : CallerArgSecrecy) (callee : CalleeLeakageContract) : Bool :=
  (caller.observerModelName == callee.observerModelName) &&
  decide (callee.arity ≤ 4) &&
  argSlotCompatible caller callee 0 &&
  argSlotCompatible caller callee 1 &&
  argSlotCompatible caller callee 2 &&
  argSlotCompatible caller callee 3 &&
  callee.retSecrecy.le caller.expectedRetSecrecy &&
  callee.outMemSecrecy.le caller.expectedOutMemSecrecy

/-- Semantic satisfaction of a `CalleeLeakageContract` by a concrete callee `lc` under `obs`:
1. `obs.name = contract.observerModelName` (exact observer-model binding),
2. Any two public-equivalent callee entry states (`contract.pubEq c1 c2`) produce IDENTICAL
   leakage observations under `obs` (`obs.observeTrace (obs.calleeTrace lc c1) = obs.observeTrace (obs.calleeTrace lc c2)`). -/
def CalleeLeakageContractHolds (obs : ObserverModel) (lc : RALinkedCallee)
    (contract : CalleeLeakageContract) : Prop :=
  obs.name = contract.observerModelName ∧
  (∀ c1 c2 : MemAbiInitState,
    contract.pubEq c1 c2 →
    obs.observeTrace (obs.calleeTrace lc c1) = obs.observeTrace (obs.calleeTrace lc c2))

/-! ============================================================================
    SECTION 3: Compositional Leakage Soundness (`composed_leakage_sound`)
    ============================================================================ -/

/-- Caller-side agreement obligation for explicitly declassified arguments and extra public memory
at a call site `(a, b)` invoking `lc` under `contract`:
- Every argument index `i` explicitly authorized for declassification by BOTH caller and callee
  must actually hold equal values across the two runs (`a.regs (argIndexGpr i) = b.regs (argIndexGpr i)`).
- Any `extraPubMemEq` declared by `contract` must hold on `(mkCallChildInit a next rr, mkCallChildInit b next rr)`.
(When `callerDeclass = DeclassificationPolicy.none` and `extraPubMemEq = True`, this obligation is
vacuously `True`!) -/
def CallSiteDeclassAndMemAgree (callerDeclass : DeclassificationPolicy)
    (contract : CalleeLeakageContract) (rr : List MemRange)
    (a b : RALinkedState) (next : Nat) : Prop :=
  (∀ i : Nat, i < contract.arity →
    callerDeclass.isArgDeclassified i = true →
    contract.permittedDeclass.isArgDeclassified i = true →
    a.regs (argIndexGpr i) = b.regs (argIndexGpr i)) ∧
  contract.extraPubMemEq (mkCallChildInit a next rr) (mkCallChildInit b next rr)

private theorem callSiteCompatible_argSlot {caller : CallerArgSecrecy} {callee : CalleeLeakageContract}
    (hcompat : callSiteCompatible caller callee = true) {i : Nat} (hi : i < callee.arity) :
    argSlotCompatible caller callee i = true := by
  unfold callSiteCompatible at hcompat
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcompat
  have har : callee.arity ≤ 4 := hcompat.1.1.1.1.1.1.2
  have h0 : argSlotCompatible caller callee 0 = true := hcompat.1.1.1.1.1.2
  have h1 : argSlotCompatible caller callee 1 = true := hcompat.1.1.1.1.2
  have h2 : argSlotCompatible caller callee 2 = true := hcompat.1.1.1.2
  have h3 : argSlotCompatible caller callee 3 = true := hcompat.1.1.2
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | n + 4 => omega

/-- Key bridge lemma: `CtTaintAgree t a b` + `callSiteCompatible = true` + `t.regPub .rsp = true`
discharges `contract.pubEq (mkCallChildInit a next rr) (mkCallChildInit b next rr)`! -/
theorem taintAgree_and_callSiteCompatible_implies_pubEq
    {obsName : String} {t : CtTaint} {callerDeclass : DeclassificationPolicy}
    {expectedRet expectedOutMem : SecrecyLabel}
    {contract : CalleeLeakageContract} {rr : List MemRange}
    {a b : RALinkedState} {next : Nat}
    (hcompat : callSiteCompatible
      (callerArgSecrecyFromTaint obsName t callerDeclass expectedRet expectedOutMem) contract = true)
    (hrspPub : t.regPub .rsp = true)
    (hag : CtTaintAgree t a b)
    (hdeclass : CallSiteDeclassAndMemAgree callerDeclass contract rr a b next) :
    contract.pubEq (mkCallChildInit a next rr) (mkCallChildInit b next rr) := by
  refine ⟨?_, rfl, ?_, hdeclass.2⟩
  · dsimp only [mkCallChildInit]
    rw [hag.1 .rsp hrspPub]
  · intro i hi hpub
    have hslot := callSiteCompatible_argSlot hcompat hi
    unfold argSlotCompatible at hslot
    simp only [hi, ↓reduceIte, callerArgSecrecyFromTaint] at hslot
    have hvalEq : a.regs (argIndexGpr i) = b.regs (argIndexGpr i) := by
      cases hreg : t.regPub (argIndexGpr i) with
      | true => exact hag.1 (argIndexGpr i) hreg
      | false =>
        simp only [hreg, Bool.false_eq_true, ↓reduceIte, hpub, Bool.and_eq_true] at hslot
        exact hdeclass.1 i hi hslot.1 hslot.2
    have har : contract.arity ≤ 4 := by
      unfold callSiteCompatible at hcompat
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcompat
      exact hcompat.1.1.1.1.1.1.2
    match i with
    | 0 => exact hvalEq
    | 1 => exact hvalEq
    | 2 => exact hvalEq
    | 3 => exact hvalEq
    | n + 4 => omega

/-- Complete compositional leakage bundle tying a checked caller `c : CtSite` and its callees
to a single shared full `ObserverModel` `obs`, per-callee `CalleeLeakageContract`s, and
fail-closed `callSiteCompatible = true` at every checked call site! -/
structure ComposedLeakageEnv (c : CtSite) (obs : ObserverModel) where
  obs_full_pc   : obs.observeFetchPc = true
  obs_full_br   : obs.observeBranch = true
  obs_full_mem  : obs.observeMemAddr = true
  obs_full_call : obs.observeCalleeTrace = true
  obs_matches   : c.childTrace = obs.calleeTrace
  unique_callees : ∀ {l r}, l ∈ c.children → r ∈ c.children → l.targetOff = r.targetOff → l = r
  abi_sound     : ∀ l ∈ c.children, CalleeInterfaceHolds l
  calleeContract : RALinkedCallee → CalleeLeakageContract
  callerDeclass  : DeclassificationPolicy := DeclassificationPolicy.none
  callee_sound  : ∀ l ∈ c.children, CalleeLeakageContractHolds obs l (calleeContract l)
  call_sites_compatible :
    ∀ {pc rel next t lc}, lc ∈ c.children →
      decodeLinkedAt c.image pc = some (.callRel32 rel, next) →
      applyRel32 next rel = some lc.targetOff →
      c.atPc pc = some t →
      callSiteCompatible
        (callerArgSecrecyFromTaint obs.name t callerDeclass)
        (calleeContract lc) = true
  call_sites_declass_agree :
    ∀ {a b : RALinkedState} {rel next t lc}, lc ∈ c.children →
      decodeLinkedAt c.image a.pc = some (.callRel32 rel, next) →
      applyRel32 next rel = some lc.targetOff →
      a.pc = b.pc →
      c.atPc a.pc = some t →
      CtTaintAgree t a b →
      CallSiteDeclassAndMemAgree callerDeclass (calleeContract lc) c.rr a b next

private theorem callSite_rspPub_of_checked {c : CtSite} (checked : c.Checked)
    {pc rel next t}
    (hdec : decodeLinkedAt c.image pc = some (.callRel32 rel, next))
    (hat : c.atPc pc = some t) :
    t.regPub .rsp = true := by
  have hle : c.base ≤ pc := by
    -- Extract `c.base ≤ pc` directly from `lookupCtInv (shiftInv c.base c.inv) pc = some t`
    have haux : ∀ (inv : NobleWholeProtocolCryptoByteProof.CtInv),
        NobleWholeProtocolCryptoByteProof.lookupCtInv
          (NobleWholeProtocolCryptoByteProof.shiftInv c.base inv) pc = some t → c.base ≤ pc := by
      intro inv h
      induction inv with
      | nil => cases h
      | cons pair tl ih =>
        rcases pair with ⟨p, u⟩
        change NobleWholeProtocolCryptoByteProof.lookupCtInv
          ((c.base + p, u) :: NobleWholeProtocolCryptoByteProof.shiftInv c.base tl) pc = some t at h
        rw [NobleWholeProtocolCryptoByteProof.lookupCtInv] at h
        split at h
        · rename_i he; rw [← beq_iff_eq.mp he]; exact Nat.le_add_right _ _
        · exact ih h
    exact haux c.inv hat
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hshift : NobleWholeProtocolCryptoByteProof.lookupCtInv c.inv j = some t := by
    have haux : ∀ (inv : NobleWholeProtocolCryptoByteProof.CtInv),
        NobleWholeProtocolCryptoByteProof.lookupCtInv
          (NobleWholeProtocolCryptoByteProof.shiftInv c.base inv) (c.base + j) =
        NobleWholeProtocolCryptoByteProof.lookupCtInv inv j := by
      intro inv
      induction inv with
      | nil => rfl
      | cons pair tl ih =>
        rcases pair with ⟨p, u⟩
        change NobleWholeProtocolCryptoByteProof.lookupCtInv
          ((c.base + p, u) :: NobleWholeProtocolCryptoByteProof.shiftInv c.base tl) (c.base + j) = _
        simp only [NobleWholeProtocolCryptoByteProof.lookupCtInv, beq_iff_eq,
          Nat.add_left_cancel_iff, ih]
    rw [CtSite.atPc, haux] at hat
    exact hat
  obtain ⟨inst, next0, post, hdec0, hstep, _⟩ :=
    NobleWholeProtocolCryptoByteProof.ctCfg_fetch checked.1 checked.2 hshift
  have hdecShift : decodeLinkedAt c.image (c.base + j) = some (inst, c.base + next0) := by
    unfold decodeLinkedAt at hdec0 ⊢
    rw [List.drop_drop] at hdec0
    split at hdec0
    · cases hdec0; simp only [Nat.add_assoc]
    · cases hdec0
  rw [hdec] at hdecShift
  injection hdecShift with hpair
  injection hpair with hinst _
  subst hinst
  exact (NobleWholeProtocolCryptoByteProof.ctStepInst_callRel32 hstep).2.1

/-- Derive `CtSite.Contracts` from a `ComposedLeakageEnv` + checked caller `c.Checked`. -/
theorem composedLeakageEnv_to_ctContracts {c : CtSite} {obs : ObserverModel}
    (checked : c.Checked) (env : ComposedLeakageEnv c obs) :
    c.Contracts where
  unique := env.unique_callees
  abi := env.abi_sound
  ct := by
    intro a b rel next t lc hmem hdec htgt hpc hat hag
    have hcompat := env.call_sites_compatible hmem hdec htgt hat
    have hrspPub := callSite_rspPub_of_checked checked hdec hat
    have hdeclass := env.call_sites_declass_agree hmem hdec htgt hpc hat hag
    have hpubEq := taintAgree_and_callSiteCompatible_implies_pubEq hcompat hrspPub hag hdeclass
    have hobsEq := (env.callee_sound lc hmem).2 _ _ hpubEq
    rw [observeTrace_full_eq_id obs env.obs_full_pc env.obs_full_br env.obs_full_mem,
        observeTrace_full_eq_id obs env.obs_full_pc env.obs_full_br env.obs_full_mem] at hobsEq
    rw [env.obs_matches]
    exact hobsEq

/-- **Compositional Leakage Soundness Theorem (`composed_leakage_sound`)**:
If a checked caller `c : CtSite` and all its callees satisfy their `CalleeLeakageContract`s under
the same named `ObserverModel` `obs` and every call site passes `callSiteCompatible = true`, then
ANY two halting runs `(ra, rb)` starting from public-equivalent inputs (`CtTaintAgree c.entry a b`)
execute the exact same number of steps (`n = m`) and produce IDENTICAL complete leakage
observations (`tr = ur` and `obs.observeTrace tr = obs.observeTrace ur`) across arbitrary
independent adversarial post-call havoc schedules `h, g`! -/
theorem composed_leakage_sound {c : CtSite} {obs : ObserverModel}
    {bit : Bool} {h g : RAHavoc} {a b x y : RALinkedState}
    {tr ur : List CtLeakEvent} {n m : Nat}
    (checked : c.Checked)
    (env : ComposedLeakageEnv c obs)
    (sa : c.Safe bit h a) (sb : c.Safe bit g b)
    (aa : a.pc = c.base) (bb : b.pc = c.base)
    (la : a.halted = false) (lb : b.halted = false)
    (ag : CtTaintAgree c.entry a b)
    (ra : c.Run h n a x tr) (rb : c.Run g m b y ur)
    (hx : x.halted = true) (hy : y.halted = true) :
    n = m ∧ tr = ur ∧ obs.observeTrace tr = obs.observeTrace ur := by
  have hcontracts := composedLeakageEnv_to_ctContracts checked env
  obtain ⟨hnm, htr⟩ := checkCtCfg_sound checked hcontracts sa sb aa bb la lb ag ra rb hx hy
  exact ⟨hnm, htr, congrArg obs.observeTrace htr⟩

/-! ============================================================================
    SECTION 4: Two Fail-Closed Negative Control Theorems
    ============================================================================ -/

/-- **Negative Control 1 (`neg_secret_to_public_callee_arg_rejected`)**:
Passing ANY caller argument labeled `Secret` at index `i < callee.arity` into a callee parameter
declared `Public` WITHOUT caller-side declassification authorization (`caller.callerDeclass.isArgDeclassified i = false`)
ALWAYS fails closed with `callSiteCompatible caller callee = false` — even if an untrusted callee
producer tries to evade the caller's secrecy requirement by declaring ALL parameters `Public` AND
setting `callee.permittedDeclass` to `[0, 1, 2, 3]`! -/
theorem neg_secret_to_public_callee_arg_rejected
    (caller : CallerArgSecrecy) (callee : CalleeLeakageContract)
    (i : Nat) (hi : i < callee.arity)
    (hsec : caller.argSecrecy i = .Secret)
    (hpub : callee.paramSecrecy i = .Public)
    (hnodeclass : caller.callerDeclass.isArgDeclassified i = false) :
    callSiteCompatible caller callee = false := by
  cases hcompat : callSiteCompatible caller callee with
  | false => rfl
  | true =>
    exfalso
    have hslot := callSiteCompatible_argSlot hcompat hi
    unfold argSlotCompatible at hslot
    simp only [hi, ↓reduceIte, hsec, hpub, hnodeclass, Bool.false_and] at hslot
    exact Bool.noConfusion hslot

/-- Concrete `rfl` witness for Negative Control 1: caller passes a `Secret` key in `rdi` (arg 0)
to a hostile callee declaring ALL parameters `Public` and unilaterally opening `permittedDeclass = [0,1,2,3]`
→ rejected fail-closed (`= false := rfl`)! -/
def negHostileAllPublicCallee : CalleeLeakageContract where
  observerModelName := fullCtObserverName
  arity := 2
  paramSecrecy := fun _ => .Public
  retSecrecy := .Public
  outMemSecrecy := .Public
  permittedDeclass := { declassifiedArgIndices := [0, 1, 2, 3] }

def negSecretKeyCallerArgs : CallerArgSecrecy where
  observerModelName := fullCtObserverName
  argSecrecy := fun i => if i == 0 then .Secret else .Public
  callerDeclass := DeclassificationPolicy.none

theorem neg_hostile_all_public_evasion_rejected_rfl :
    callSiteCompatible negSecretKeyCallerArgs negHostileAllPublicCallee = false := rfl

/-- **Negative Control 2 (`neg_differing_callee_trace_breaks_composition`)**:
If a callee `lc` produces differing leakage observations under `obs` on two public-equivalent
inputs (`contract.pubEq c1 c2`), then:
1. `¬ CalleeLeakageContractHolds obs lc contract` (the callee fails its leakage contract),
2. At any caller call site reaching `(a, b)` with those child entry states, `¬ c.Contracts`
   (refuting `NobleCtComposition`'s composition precondition), AND
3. Two single-step composed caller call transitions at `(a, b)` produce STRICTLY DIFFERING
   complete leakage observations (`trA ≠ trB` and `obs.observeTrace trA ≠ obs.observeTrace trB`)! -/
theorem neg_differing_callee_trace_breaks_composition
    {c : CtSite} {obs : ObserverModel} {lc : RALinkedCallee}
    {contract : CalleeLeakageContract}
    {a b : RALinkedState} {rel : BitVec 32} {next : Nat} {t : CtTaint}
    (hfullPc : obs.observeFetchPc = true)
    (hfullBr : obs.observeBranch = true)
    (hfullMem : obs.observeMemAddr = true)
    (hmatch : c.childTrace = obs.calleeTrace)
    (hmem : lc ∈ c.children)
    (hdec : decodeLinkedAt c.image a.pc = some (.callRel32 rel, next))
    (htgt : applyRel32 next rel = some lc.targetOff)
    (hpc : a.pc = b.pc)
    (hrsp : a.regs .rsp = b.regs .rsp)
    (hat : c.atPc a.pc = some t)
    (hag : CtTaintAgree t a b)
    (hpubEq : contract.pubEq (mkCallChildInit a next c.rr) (mkCallChildInit b next c.rr))
    (hdiff : obs.observeTrace (obs.calleeTrace lc (mkCallChildInit a next c.rr)) ≠
             obs.observeTrace (obs.calleeTrace lc (mkCallChildInit b next c.rr))) :
    ¬ CalleeLeakageContractHolds obs lc contract ∧
    ¬ c.Contracts ∧
    (instLeakEvents (.callRel32 rel) a ++ c.childTrace lc (mkCallChildInit a next c.rr) ≠
     instLeakEvents (.callRel32 rel) b ++ c.childTrace lc (mkCallChildInit b next c.rr)) ∧
    (obs.observeTrace (instLeakEvents (.callRel32 rel) a ++ c.childTrace lc (mkCallChildInit a next c.rr)) ≠
     obs.observeTrace (instLeakEvents (.callRel32 rel) b ++ c.childTrace lc (mkCallChildInit b next c.rr))) := by
  have hrawDiff : obs.calleeTrace lc (mkCallChildInit a next c.rr) ≠
      obs.calleeTrace lc (mkCallChildInit b next c.rr) := by
    intro heq; apply hdiff; rw [heq]
  have hchildDiff : c.childTrace lc (mkCallChildInit a next c.rr) ≠
      c.childTrace lc (mkCallChildInit b next c.rr) := by
    rw [hmatch]; exact hrawDiff
  have hcallEvEq : instLeakEvents (.callRel32 rel) a = instLeakEvents (.callRel32 rel) b := by
    simp [instLeakEvents, hpc, hrsp]
  have htrNe : instLeakEvents (.callRel32 rel) a ++ c.childTrace lc (mkCallChildInit a next c.rr) ≠
      instLeakEvents (.callRel32 rel) b ++ c.childTrace lc (mkCallChildInit b next c.rr) := by
    intro htrEq
    rw [hcallEvEq] at htrEq
    exact hchildDiff (List.append_cancel_left htrEq)
  refine ⟨fun hholds => hdiff (hholds.2 _ _ hpubEq),
          differing_child_trace_refuses_composition hmem hdec htgt hpc hat hag hchildDiff,
          htrNe, ?_⟩
  rw [observeTrace_full_eq_id obs hfullPc hfullBr hfullMem,
      observeTrace_full_eq_id obs hfullPc hfullBr hfullMem]
  exact htrNe

/-- Concrete two-run witness for Negative Control 2: a callee whose observation branches on secret
`rdi` (`0#64` vs `1#64`) while claiming `rdi` is `Secret` (so `pubEq` holds with equal `rsi/rsp0/retAddr`)
exhibits strictly diverging traces (`[branch 0 false] ≠ [branch 0 true]`) and violates
`CalleeLeakageContractHolds`! -/
def negLeakyBranchCalleeContract : CalleeLeakageContract where
  observerModelName := fullCtObserverName
  arity := 2
  paramSecrecy := fun i => if i == 0 then .Secret else .Public
  retSecrecy := .Secret
  outMemSecrecy := .Secret

def negLeakyObserver : ObserverModel :=
  mkFullCtObserver (fun _ cInit => [.branch 0 (cInit.rdi != 0#64)])

theorem neg_leaky_callee_witness_fails_contract (lc : RALinkedCallee) :
    ¬ CalleeLeakageContractHolds negLeakyObserver lc negLeakyBranchCalleeContract := by
  intro hholds
  let c1 : MemAbiInitState :=
    { rdi := 0#64, rsi := 42#64, rdx := 0#64, rcx := 0#64,
      rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
      rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
      rsp0 := 0x1008#64, zf0 := none, sf0 := none, of0 := none, cf0 := none,
      mem0 := fun _ => 0, readable := [], retAddr := 0x20#64 }
  let c2 : MemAbiInitState := { c1 with rdi := 1#64 }
  have hpub : negLeakyBranchCalleeContract.pubEq c1 c2 := by
    refine ⟨rfl, rfl, ?_, trivial⟩
    intro i hi hpubI
    match i with
    | 0 => simp [negLeakyBranchCalleeContract] at hpubI
    | 1 => rfl
    | n + 2 => simp only [negLeakyBranchCalleeContract] at hi; omega
  have heq := hholds.2 c1 c2 hpub
  have h1 : negLeakyObserver.observeTrace (negLeakyObserver.calleeTrace lc c1) = [.branch 0 false] := rfl
  have h2 : negLeakyObserver.observeTrace (negLeakyObserver.calleeTrace lc c2) = [.branch 0 true] := rfl
  rw [h1, h2] at heq
  cases heq

/-! ============================================================================
    SECTION 5: Microarchitectural Observer & Hardware DIT Allowlist (`r[ISACORR-CT-01]`)
    ============================================================================ -/

/-- Target hardware Data-Independent Timing (DIT) architectural mode:
    Intel DOITM (`IA32_UARCH_MISC_CTL`), ARMv8.4-DIT (`PSTATE.DIT`), or RISC-V `Zkt`. -/
inductive MicroArchDitIsa where
  | x86_64_doitm
  | aarch64_dit
  | riscv64_zkt
  deriving DecidableEq, Repr

/-- Microarchitectural instruction latency class distinguishing hardware-DIT fixed-latency
    operations from data-dependent variable-latency operations (`DIV`/`IDIV`/`REM`/`SQRT`). -/
inductive MicroArchOpcodeClass where
  | movRegImm
  | addSubBitwise
  | fixedShift
  | fixedMul
  | cmovSelect
  | cmpTest
  | memLoadStore
  | branchJumpCallRet
  | varLatDiv
  | varLatIdiv
  | varLatRem
  | varLatSqrt
  deriving DecidableEq, Repr

/-- Hardware DIT opcode allowlist (Intel DOITM / ARMv8.4-DIT / RISC-V Zkt):
    explicitly excludes variable-latency `DIV`/`IDIV`/`REM`/`SQRT` on secret operands. -/
def isHardwareDitAllowed : MicroArchOpcodeClass → Bool
  | .movRegImm         => true
  | .addSubBitwise     => true
  | .fixedShift        => true
  | .fixedMul          => true
  | .cmovSelect        => true
  | .cmpTest           => true
  | .memLoadStore      => true
  | .branchJumpCallRet => true
  | .varLatDiv         => false
  | .varLatIdiv        => false
  | .varLatRem         => false
  | .varLatSqrt        => false

/-- Exhaustive classification of Noble's `X86_64RegAllocSem.X86Inst` (zero wildcard catch-alls). -/
def x86InstOpcodeClass : X86_64RegAllocSem.X86Inst → MicroArchOpcodeClass
  | .pushReg _          => .memLoadStore
  | .popReg _           => .memLoadStore
  | .movRR _ _          => .movRegImm
  | .movImm64 _ _       => .movRegImm
  | .movImm32Z _ _      => .movRegImm
  | .movImm32S _ _      => .movRegImm
  | .xorSelf32 _        => .addSubBitwise
  | .aluRR _ _ _        => .addSubBitwise
  | .aluRI8 _ _ _       => .addSubBitwise
  | .aluRI32 _ _ _      => .addSubBitwise
  | .imulRR _ _         => .fixedMul
  | .shiftCl _ _        => .fixedShift
  | .shiftImm8 _ _ _    => .fixedShift
  | .cmpRR _ _          => .cmpTest
  | .cmpRI8 _ _         => .cmpTest
  | .cmpRI32 _ _        => .cmpTest
  | .testSelf _         => .cmpTest
  | .incReg _           => .addSubBitwise
  | .setccAl _          => .cmovSelect
  | .movzxAl _          => .movRegImm
  | .loadSpill _ _      => .memLoadStore
  | .storeSpill _ _     => .memLoadStore
  | .loadMemIdx _ _ _   => .memLoadStore
  | .storeMemIdx _ _ _  => .memLoadStore
  | .jccRel32 _ _       => .branchJumpCallRet
  | .jmpRel32 _         => .branchJumpCallRet
  | .ret                => .branchJumpCallRet

/-- Exhaustive classification of Noble's `LinkedX86Inst` (zero wildcard catch-alls). -/
def linkedInstOpcodeClass : LinkedX86Inst → MicroArchOpcodeClass
  | .base inst          => x86InstOpcodeClass inst
  | .callRel32 _        => .branchJumpCallRet
  | .loadMemSub _ _ _ _ => .memLoadStore
  | .storeMemSub _ _ _ _ => .memLoadStore
  | .bswap16Reg _       => .addSubBitwise
  | .bswap32Reg _       => .addSubBitwise
  | .bswap64Reg _       => .addSubBitwise
  | .loadSpillNeg128 _  => .memLoadStore
  | .storeSpillNeg128 _ => .memLoadStore
  | .loadSpill32 _ _    => .memLoadStore
  | .storeSpill32 _ _   => .memLoadStore

/-- Every instruction in Noble's verified `LinkedX86Inst` backend lies strictly inside the
    hardware DIT opcode allowlist (zero `DIV`/`IDIV`/`REM`/`SQRT` instructions exist in the ISA subset). -/
theorem linkedInst_all_dit_allowed (inst : LinkedX86Inst) :
    isHardwareDitAllowed (linkedInstOpcodeClass inst) = true := by
  cases inst with
  | base b => cases b <;> rfl
  | callRel32 _ => rfl
  | loadMemSub _ _ _ _ => rfl
  | storeMemSub _ _ _ _ => rfl
  | bswap16Reg _ => rfl
  | bswap32Reg _ => rfl
  | bswap64Reg _ => rfl
  | loadSpillNeg128 _ => rfl
  | storeSpillNeg128 _ => rfl
  | loadSpill32 _ _ => rfl
  | storeSpill32 _ _ => rfl

/-- Project a 64-bit byte address to its 64-byte cache-line index (`addr >>> 6`). -/
def cacheLineIndex (addr : BitVec 64) : BitVec 64 := addr >>> 6

/-- Microarchitectural side-channel observation emitted per architectural event:
    - `pcFetch`: instruction fetch PC,
    - `branchDir`: branch-predictor PC & taken/not-taken outcome,
    - `cacheLineLoad` / `cacheLineStore`: 64-byte cache-line access index (`addr >>> 6`),
    - `varLatTiming`: data-dependent execution latency observation for non-DIT opcodes
      (`DIV`/`IDIV`/`REM`/`SQRT`) leaking the secret operand value. -/
inductive MicroArchEvent where
  | pcFetch        (pc : Nat)
  | branchDir      (pc : Nat) (taken : Bool)
  | cacheLineLoad  (lineIdx : BitVec 64)
  | cacheLineStore (lineIdx : BitVec 64)
  | varLatTiming   (pc : Nat) (op : MicroArchOpcodeClass) (operandVal : BitVec 64)
  deriving DecidableEq, Repr

/-- Parameterized microarchitectural observer (`MicroArchObserver`, `r[ISACORR-CT-01]`):
    tracks 64-byte cache-line access addresses (`addr >>> cacheLineShift`), PC & branch-direction
    trace, and the hardware DIT (Intel DOITM / ARMv8.4-DIT / RISC-V Zkt) opcode allowlist.
    Speculative transient execution (Spectre/Meltdown) remains honestly outside this observer
    and is disclosed in `ResidualAssumption::CpuMicroarchitecture`. -/
structure MicroArchObserver where
  name             : String
  isa              : MicroArchDitIsa
  cacheLineShift   : Nat := 6
  observePc        : Bool := true
  observeBranchDir : Bool := true
  observeCacheLine : Bool := true
  ditAllowlist     : MicroArchOpcodeClass → Bool := isHardwareDitAllowed
  calleeTrace      : RALinkedCallee → MemAbiInitState → List CtLeakEvent

/-- Canonical microarchitectural DIT observer name. -/
def microArchDitObserverName : String := "noble-microarch-dit-cacheline64-pc-branch/v1"

/-- Construct the canonical 64-byte cache-line + PC/branch + hardware-DIT `MicroArchObserver`. -/
def mkHardwareDitObserver (isa : MicroArchDitIsa)
    (calleeTrace : RALinkedCallee → MemAbiInitState → List CtLeakEvent) : MicroArchObserver where
  name             := microArchDitObserverName
  isa              := isa
  cacheLineShift   := 6
  observePc        := true
  observeBranchDir := true
  observeCacheLine := true
  ditAllowlist     := isHardwareDitAllowed
  calleeTrace      := calleeTrace

/-- Project a single architectural `CtLeakEvent` to its `MicroArchEvent` (projecting every load/store
    address to its 64-byte cache line `addr >>> obs.cacheLineShift`). -/
def MicroArchObserver.observeEvent (obs : MicroArchObserver) (ev : CtLeakEvent) :
    Option MicroArchEvent :=
  match ev with
  | .fetchPc pc      => if obs.observePc then some (.pcFetch pc) else none
  | .branch pc taken => if obs.observeBranchDir then some (.branchDir pc taken) else none
  | .memLoad addr _  => if obs.observeCacheLine then some (.cacheLineLoad (addr >>> obs.cacheLineShift)) else none
  | .memStore addr _ => if obs.observeCacheLine then some (.cacheLineStore (addr >>> obs.cacheLineShift)) else none

/-- Project a complete `CtLeakEvent` trace under `MicroArchObserver`. -/
def MicroArchObserver.observeTrace (obs : MicroArchObserver) (tr : List CtLeakEvent) :
    List MicroArchEvent :=
  tr.filterMap obs.observeEvent

/-- Observe an instruction outside or inside the hardware DIT allowlist executing on `operandVal`:
    - Inside `obs.ditAllowlist`: emits only `[.pcFetch pc]` (data-independent timing).
    - Outside `obs.ditAllowlist` (e.g., `DIV`/`IDIV`/`REM`/`SQRT`): leaks `operandVal` via
      `varLatTiming`! -/
def MicroArchObserver.observeOpcodeStep (obs : MicroArchObserver) (pc : Nat)
    (op : MicroArchOpcodeClass) (operandVal : BitVec 64) : List MicroArchEvent :=
  let base := if obs.observePc then [.pcFetch pc] else []
  if obs.ditAllowlist op then base else base ++ [.varLatTiming pc op operandVal]

/-- Extract the concrete 64-bit operand value consumed by a microarchitectural execution unit
    for `inst` at architectural state `st` (exhaustive over `LinkedX86Inst` & `X86Inst`). -/
def instOperandVal (inst : LinkedX86Inst) (st : RALinkedState) : BitVec 64 :=
  match inst with
  | .callRel32 _           => st.regs .rsp
  | .loadMemSub _ _ b _    => st.regs b
  | .storeMemSub _ _ _ v   => st.regs v
  | .bswap16Reg r          => st.regs r
  | .bswap32Reg r          => st.regs r
  | .bswap64Reg r          => st.regs r
  | .loadSpillNeg128 dst   => st.regs dst
  | .storeSpillNeg128 src  => st.regs src
  | .loadSpill32 dst _     => st.regs dst
  | .storeSpill32 _ src    => st.regs src
  | .base b =>
    match b with
    | .pushReg r           => st.regs r
    | .popReg r            => st.regs r
    | .movRR _ src         => st.regs src
    | .movImm64 _ imm      => imm
    | .movImm32Z _ imm     => BitVec.zeroExtend 64 imm
    | .movImm32S _ imm     => BitVec.signExtend 64 imm
    | .xorSelf32 r         => st.regs r
    | .aluRR _ _ src       => st.regs src
    | .aluRI8 _ dst _      => st.regs dst
    | .aluRI32 _ dst _     => st.regs dst
    | .imulRR _ src        => st.regs src
    | .shiftCl _ dst       => st.regs dst
    | .shiftImm8 _ dst _   => st.regs dst
    | .cmpRR _ rhs         => st.regs rhs
    | .cmpRI8 lhs _        => st.regs lhs
    | .cmpRI32 lhs _       => st.regs lhs
    | .testSelf r          => st.regs r
    | .incReg r            => st.regs r
    | .setccAl _           => st.regs .rax
    | .movzxAl dst         => st.regs dst
    | .loadSpill dst _     => st.regs dst
    | .storeSpill _ src    => st.regs src
    | .loadMemIdx _ b _    => st.regs b
    | .storeMemIdx _ _ v   => st.regs v
    | .jccRel32 _ _        => st.regs .rax
    | .jmpRel32 _          => st.regs .rax
    | .ret                 => st.regs .rsp

/-- Observe a single decoded `LinkedX86Inst` step under `MicroArchObserver`, directly threading
    `observeOpcodeStep` (hardware DIT allowlist + variable-latency operand check) alongside
    the instruction's branch-direction and 64-byte cache-line events. -/
def MicroArchObserver.observeInstStep (obs : MicroArchObserver)
    (inst : LinkedX86Inst) (st : RALinkedState) : List MicroArchEvent :=
  obs.observeOpcodeStep st.pc (linkedInstOpcodeClass inst) (instOperandVal inst st) ++
  (instLeakEvents inst st).tail.filterMap obs.observeEvent

/-- Single-step microarchitectural logged execution directly threading `mobs.observeInstStep`
    (hence `mobs.observeOpcodeStep`) at every decoded instruction and `mobs.calleeTrace` at
    every `.callRel32` call site. -/
inductive StepMicroArchLogged (c : CtSite) (mobs : MicroArchObserver) (h : RAHavoc) :
    RALinkedState → RALinkedState → List MicroArchEvent → Prop where
  | nonCall (st st' : RALinkedState) (inst : LinkedX86Inst) (nextPc : Nat)
      (hrun : st.halted = false)
      (hdec : decodeLinkedAt c.image st.pc = some (inst, nextPc))
      (hstep : X86_64RegAllocLinkedSem.stepRANonCall c.rr c.wr inst st nextPc = some st') :
      StepMicroArchLogged c mobs h st st' (mobs.observeInstStep inst st)
  | callRel32 (st : RALinkedState) (rel32 : BitVec 32) (nextPc targetOff : Nat)
      (lc : RALinkedCallee) (fuel childPeak : Nat) (cPost : MemAbiPostState)
      (hrun : st.halted = false)
      (hdec : decodeLinkedAt c.image st.pc = some (.callRel32 rel32, nextPc))
      (halign : (st.regs .rsp).toNat % 16 = 0)
      (htgt : applyRel32 nextPc rel32 = some targetOff)
      (hmemLc : lc ∈ c.children)
      (hoff : lc.targetOff = targetOff)
      (hbytes : X86_64CallLinkSem.hasBytesAt c.image targetOff lc.calleeBytes)
      (hchildDisj : StackMemDisjoint (st.regs .rsp - 8#64) lc.contract.calleeStackBytes c.rr c.wr)
      (hchildPre :
        let childRsp0 := st.regs .rsp - 8#64
        let memPushed := X86_64RegAllocSem.writeMem64Le st.mem childRsp0 (BitVec.ofNat 64 nextPc)
        lc.contract.precond (st.regs .rdi) (st.regs .rsi) (st.regs .rdx) (st.regs .rcx)
          memPushed c.rr c.wr)
      (hcallExec :
        let cInit := mkCallChildInit st nextPc c.rr
        lc.execFn lc.calleeBytes c.wr fuel cInit = some cPost ∧
        lc.peakStackFn lc.calleeBytes c.wr fuel cInit = some childPeak ∧
        cPost.retPc = BitVec.ofNat 64 nextPc ∧
        cPost.rsp = st.regs .rsp) :
      StepMicroArchLogged c mobs h st
        { regs := X86_64RegAllocLinkedSem.applyCallPostRegs cPost (h.callerSaved st.callCount)
          flags := h.flags st.callCount
          mem := fun a =>
            if X86_64RegAllocLinkedSem.inStackRegionB (st.regs .rsp - 8#64) lc.contract.calleeStackBytes a
            then h.childStack st.callCount a
            else cPost.mem a
          pc := nextPc
          halted := false
          retPc := st.retPc
          stackDepth := st.stackDepth
          peakStack := Nat.max st.peakStack (st.stackDepth + 8 + childPeak)
          callCount := st.callCount + 1 }
        (mobs.observeInstStep (.callRel32 rel32) st ++
          mobs.observeTrace (mobs.calleeTrace lc (mkCallChildInit st nextPc c.rr)))

/-- Multi-step microarchitectural logged execution accumulating exact `MicroArchEvent` traces
    generated directly by `mobs.observeOpcodeStep` + `mobs.observeEvent` + `mobs.calleeTrace`. -/
inductive ExecMicroArchLogged (c : CtSite) (mobs : MicroArchObserver) (h : RAHavoc) :
    Nat → RALinkedState → RALinkedState → List MicroArchEvent → Prop where
  | refl (st : RALinkedState) :
      ExecMicroArchLogged c mobs h 0 st st []
  | step {n : Nat} {s0 s1 s2 : RALinkedState} {evs rest : List MicroArchEvent}
      (h1 : StepMicroArchLogged c mobs h s0 s1 evs)
      (hrest : ExecMicroArchLogged c mobs h n s1 s2 rest) :
      ExecMicroArchLogged c mobs h (n + 1) s0 s2 (evs ++ rest)

/-- Hardware DIT observer well-formedness predicate: 64-byte cache-line granularity (`shift = 6`),
    canonical hardware DIT allowlist, and every instruction in Noble's `LinkedX86Inst` backend
    permitted by `obs.ditAllowlist`. -/
def MicroArchDitDiscipline (obs : MicroArchObserver) : Prop :=
  obs.cacheLineShift = 6 ∧
  obs.ditAllowlist = isHardwareDitAllowed ∧
  (∀ inst : LinkedX86Inst, obs.ditAllowlist (linkedInstOpcodeClass inst) = true)

theorem mkHardwareDitObserver_dit_discipline (isa : MicroArchDitIsa)
    (ct : RALinkedCallee → MemAbiInitState → List CtLeakEvent) :
    MicroArchDitDiscipline (mkHardwareDitObserver isa ct) :=
  ⟨rfl, rfl, linkedInst_all_dit_allowed⟩

private theorem instLeakEvents_head_fetchPc (inst : LinkedX86Inst) (st : RALinkedState) :
    instLeakEvents inst st = .fetchPc st.pc :: (instLeakEvents inst st).tail := by
  cases inst with
  | base b => cases b <;> rfl
  | callRel32 _ => rfl
  | loadMemSub _ _ _ _ => rfl
  | storeMemSub _ _ _ _ => rfl
  | bswap16Reg _ => rfl
  | bswap32Reg _ => rfl
  | bswap64Reg _ => rfl
  | loadSpillNeg128 _ => rfl
  | storeSpillNeg128 _ => rfl
  | loadSpill32 _ _ => rfl
  | storeSpill32 _ _ => rfl

/-- Key step-level bridge: whenever `inst`'s opcode class is permitted by `mobs.ditAllowlist`,
    `mobs.observeInstStep` (which runs `mobs.observeOpcodeStep` on `instOperandVal inst st`)
    emits zero `.varLatTiming` leakage and equals `mobs.observeTrace (instLeakEvents inst st)`. -/
theorem observeInstStep_eq_observeTrace_of_dit (mobs : MicroArchObserver)
    (inst : LinkedX86Inst) (st : RALinkedState)
    (hallow : mobs.ditAllowlist (linkedInstOpcodeClass inst) = true) :
    mobs.observeInstStep inst st = mobs.observeTrace (instLeakEvents inst st) := by
  unfold MicroArchObserver.observeInstStep MicroArchObserver.observeOpcodeStep
    MicroArchObserver.observeTrace
  rw [hallow, instLeakEvents_head_fetchPc inst st]
  cases hpc : mobs.observePc with
  | true =>
    simp [MicroArchObserver.observeEvent, hpc]
  | false =>
    simp [MicroArchObserver.observeEvent, hpc]

private theorem microArch_observeTrace_append (mobs : MicroArchObserver)
    (xs ys : List CtLeakEvent) :
    mobs.observeTrace (xs ++ ys) = mobs.observeTrace xs ++ mobs.observeTrace ys := by
  unfold MicroArchObserver.observeTrace
  exact List.filterMap_append

private theorem stepMicroArchLogged_to_ctStep
    {c : CtSite} {mobs : MicroArchObserver} {h : RAHavoc}
    (hdit : MicroArchDitDiscipline mobs)
    (hcallee : mobs.calleeTrace = c.childTrace) :
    ∀ {s0 s1 : RALinkedState} {mEvs : List MicroArchEvent},
      StepMicroArchLogged c mobs h s0 s1 mEvs →
      ∃ evs, c.Step h s0 s1 evs ∧ mEvs = mobs.observeTrace evs
  | _, _, _, .nonCall st st' inst nextPc hrun hdec hstep =>
    ⟨instLeakEvents inst st,
      .nonCall st st' inst nextPc hrun hdec hstep,
      observeInstStep_eq_observeTrace_of_dit mobs inst st (hdit.2.2 inst)⟩
  | _, _, _, .callRel32 st rel32 nextPc targetOff lc fuel childPeak cPost
      hrun hdec halign htgt hmemLc hoff hbytes hchildDisj hchildPre hcallExec =>
    ⟨instLeakEvents (.callRel32 rel32) st ++ c.childTrace lc (mkCallChildInit st nextPc c.rr),
      .callRel32 st rel32 nextPc targetOff lc fuel childPeak cPost
        hrun hdec halign htgt hmemLc hoff hbytes hchildDisj hchildPre hcallExec,
      by
        rw [microArch_observeTrace_append,
            observeInstStep_eq_observeTrace_of_dit mobs (.callRel32 rel32) st
              (hdit.2.2 (.callRel32 rel32)),
            hcallee]⟩

private theorem ctStep_to_stepMicroArchLogged
    {c : CtSite} {mobs : MicroArchObserver} {h : RAHavoc}
    (hdit : MicroArchDitDiscipline mobs)
    (hcallee : mobs.calleeTrace = c.childTrace) :
    ∀ {s0 s1 : RALinkedState} {evs : List CtLeakEvent},
      c.Step h s0 s1 evs →
      StepMicroArchLogged c mobs h s0 s1 (mobs.observeTrace evs)
  | _, _, _, .nonCall st st' inst nextPc hrun hdec hstep => by
    rw [← observeInstStep_eq_observeTrace_of_dit mobs inst st (hdit.2.2 inst)]
    exact .nonCall st st' inst nextPc hrun hdec hstep
  | _, _, _, .callRel32 st rel32 nextPc targetOff lc fuel childPeak cPost
      hrun hdec halign htgt hmemLc hoff hbytes hchildDisj hchildPre hcallExec => by
    rw [microArch_observeTrace_append,
        ← observeInstStep_eq_observeTrace_of_dit mobs (.callRel32 rel32) st
          (hdit.2.2 (.callRel32 rel32)),
        ← hcallee]
    exact .callRel32 st rel32 nextPc targetOff lc fuel childPeak cPost
      hrun hdec halign htgt hmemLc hoff hbytes hchildDisj hchildPre hcallExec

/-- Sound bridge from `ExecMicroArchLogged` to `c.Run` (`ExecRALinkedCtLogged`):
    under `MicroArchDitDiscipline mobs` and `mobs.calleeTrace = c.childTrace`, every
    microarchitectural execution trace `mTr` (built directly from `mobs.observeOpcodeStep` and
    `mobs.calleeTrace`) corresponds to an exact `c.Run` architectural trace `tr` with
    `mTr = mobs.observeTrace tr`. -/
theorem execMicroArchLogged_to_ctRun_and_trace
    {c : CtSite} {mobs : MicroArchObserver} {h : RAHavoc}
    {n : Nat} {a x : RALinkedState} {mTr : List MicroArchEvent}
    (hdit : MicroArchDitDiscipline mobs)
    (hcallee : mobs.calleeTrace = c.childTrace)
    (ma : ExecMicroArchLogged c mobs h n a x mTr) :
    ∃ tr, c.Run h n a x tr ∧ mTr = mobs.observeTrace tr := by
  induction ma with
  | refl st =>
    exact ⟨[], .refl st, rfl⟩
  | step h1 _ ih =>
    obtain ⟨evs, hStep, hEvsEq⟩ := stepMicroArchLogged_to_ctStep hdit hcallee h1
    obtain ⟨trRest, hRunRest, hmRest⟩ := ih
    exact ⟨evs ++ trRest, .step hStep hRunRest,
      by rw [microArch_observeTrace_append, hEvsEq, hmRest]⟩

/-- Lifting lemma from `c.Run` to `ExecMicroArchLogged` under `MicroArchDitDiscipline mobs`
    and `mobs.calleeTrace = c.childTrace`. -/
theorem ctRun_to_execMicroArchLogged
    {c : CtSite} {mobs : MicroArchObserver} {h : RAHavoc}
    {n : Nat} {a x : RALinkedState} {tr : List CtLeakEvent}
    (hdit : MicroArchDitDiscipline mobs)
    (hcallee : mobs.calleeTrace = c.childTrace)
    (ra : c.Run h n a x tr) :
    ExecMicroArchLogged c mobs h n a x (mobs.observeTrace tr) := by
  induction ra with
  | refl st =>
    exact .refl st
  | step h1 _ ih =>
    rw [microArch_observeTrace_append]
    exact .step (ctStep_to_stepMicroArchLogged hdit hcallee h1) ih

/-- General microarchitectural noninterference predicate for any secret-parameterized trace
    producer `run : BitVec 64 → List MicroArchEvent`. -/
def MicroArchTraceNonInterference (run : BitVec 64 → List MicroArchEvent) : Prop :=
  ∀ s1 s2 : BitVec 64, run s1 = run s2

/-- **Microarchitectural DIT Constant-Time Noninterference Theorem
    (`dit_ct_program_microarch_noninterference`)**:
    ANY program `c : CtSite` passing Noble's CT discipline (`c.Checked` + `c.Contracts`,
    discharged constructively for all shipped crypto callers by `NobleCtCompositionClosed.lean`!)
    executed directly under `ExecMicroArchLogged c mobs` (which threads `mobs.observeOpcodeStep`
    on every decoded instruction's concrete operand and `mobs.calleeTrace` at every call site,
    explicitly bound via `hcallee : mobs.calleeTrace = c.childTrace`) over hardware-DIT-allowed
    opcodes (`MicroArchDitDiscipline mobs`) produces:
    1. Exact equal step counts (`n = m`),
    2. IDENTICAL directly-observed `ExecMicroArchLogged` traces (`mTr = mUr`, covering
       `observeOpcodeStep` DIT timing, 64-byte cache-line accesses, PC fetches, branch
       directions, and `mobs.calleeTrace` sub-traces),
    3. A shared architectural leakage trace `tr` witnessed by both `c.Run` executions with
       `mTr = mobs.observeTrace tr` and `mUr = mobs.observeTrace tr`, AND
    4. 100% hardware DIT allowlist compliance across every `LinkedX86Inst` opcode! -/
theorem dit_ct_program_microarch_noninterference
    {c : CtSite} {mobs : MicroArchObserver}
    {bit : Bool} {h g : RAHavoc} {a b x y : RALinkedState}
    {mTr mUr : List MicroArchEvent} {n m : Nat}
    (checked : c.Checked)
    (contracts : c.Contracts)
    (hdit : MicroArchDitDiscipline mobs)
    (hcallee : mobs.calleeTrace = c.childTrace)
    (sa : c.Safe bit h a) (sb : c.Safe bit g b)
    (aa : a.pc = c.base) (bb : b.pc = c.base)
    (la : a.halted = false) (lb : b.halted = false)
    (ag : CtTaintAgree c.entry a b)
    (ma : ExecMicroArchLogged c mobs h n a x mTr)
    (mb : ExecMicroArchLogged c mobs g m b y mUr)
    (hx : x.halted = true) (hy : y.halted = true) :
    n = m ∧
    mTr = mUr ∧
    (∃ tr, c.Run h n a x tr ∧ c.Run g m b y tr ∧
      mTr = mobs.observeTrace tr ∧ mUr = mobs.observeTrace tr) ∧
    (∀ inst : LinkedX86Inst, mobs.ditAllowlist (linkedInstOpcodeClass inst) = true) := by
  obtain ⟨tr, ra, hmTr⟩ := execMicroArchLogged_to_ctRun_and_trace hdit hcallee ma
  obtain ⟨ur, rb, hmUr⟩ := execMicroArchLogged_to_ctRun_and_trace hdit hcallee mb
  obtain ⟨hnm, htr⟩ := checkCtCfg_sound checked contracts sa sb aa bb la lb ag ra rb hx hy
  subst htr
  exact ⟨hnm, hmTr.trans hmUr.symm, ⟨tr, ra, rb, hmTr, hmUr⟩, hdit.2.2⟩

/-- Compositional corollary lifting `ComposedLeakageEnv c obs` directly to `ExecMicroArchLogged`
    noninterference (`dit_ct_composed_env_microarch_noninterference`), explicitly binding
    `mobs.calleeTrace = obs.calleeTrace` (and hence `c.childTrace` via `env.obs_matches`). -/
theorem dit_ct_composed_env_microarch_noninterference
    {c : CtSite} {obs : ObserverModel} {mobs : MicroArchObserver}
    {bit : Bool} {h g : RAHavoc} {a b x y : RALinkedState}
    {mTr mUr : List MicroArchEvent} {n m : Nat}
    (checked : c.Checked)
    (env : ComposedLeakageEnv c obs)
    (hdit : MicroArchDitDiscipline mobs)
    (hcallee : mobs.calleeTrace = obs.calleeTrace)
    (sa : c.Safe bit h a) (sb : c.Safe bit g b)
    (aa : a.pc = c.base) (bb : b.pc = c.base)
    (la : a.halted = false) (lb : b.halted = false)
    (ag : CtTaintAgree c.entry a b)
    (ma : ExecMicroArchLogged c mobs h n a x mTr)
    (mb : ExecMicroArchLogged c mobs g m b y mUr)
    (hx : x.halted = true) (hy : y.halted = true) :
    n = m ∧
    mTr = mUr ∧
    (∃ tr, c.Run h n a x tr ∧ c.Run g m b y tr ∧
      mTr = mobs.observeTrace tr ∧ mUr = mobs.observeTrace tr) ∧
    (∀ inst : LinkedX86Inst, mobs.ditAllowlist (linkedInstOpcodeClass inst) = true) :=
  dit_ct_program_microarch_noninterference checked (composedLeakageEnv_to_ctContracts checked env)
    hdit (hcallee.trans env.obs_matches.symm) sa sb aa bb la lb ag ma mb hx hy

/-! ============================================================================
    SECTION 6: Concrete Microarchitectural Negative Controls (`r[ISACORR-CT-01]`)
    ============================================================================ -/

/-- **MicroArch Negative Control 1 (`neg_secret_indexed_cacheline_leaks`)**:
    A secret-indexed table load (`base + (secret <<< 6)` with `base = 0x10000#64`) accesses
    distinct 64-byte cache lines (`0x400#64` vs `0x401#64`) for `secret = 0#64` vs `secret = 1#64`,
    producing strictly diverging `MicroArchObserver` traces and refuting `MicroArchTraceNonInterference`! -/
def negSecretTableLoadTrace (mobs : MicroArchObserver) (secret : BitVec 64) : List MicroArchEvent :=
  mobs.observeTrace [.fetchPc 0, .memLoad (0x10000#64 + (secret <<< 6)) 8]

theorem neg_secret_indexed_cacheline_leaks (isa : MicroArchDitIsa)
    (ct : RALinkedCallee → MemAbiInitState → List CtLeakEvent) :
    let mobs := mkHardwareDitObserver isa ct
    negSecretTableLoadTrace mobs 0#64 ≠ negSecretTableLoadTrace mobs 1#64 ∧
    ¬ MicroArchTraceNonInterference (negSecretTableLoadTrace mobs) := by
  intro mobs
  have h0 : negSecretTableLoadTrace mobs 0#64 = [.pcFetch 0, .cacheLineLoad 0x400#64] := rfl
  have h1 : negSecretTableLoadTrace mobs 1#64 = [.pcFetch 0, .cacheLineLoad 0x401#64] := rfl
  have hne : negSecretTableLoadTrace mobs 0#64 ≠ negSecretTableLoadTrace mobs 1#64 := by
    rw [h0, h1]
    intro heq
    cases heq
  exact ⟨hne, fun hni => hne (hni 0#64 1#64)⟩

/-- **MicroArch Negative Control 2 (`neg_secret_branch_pc_leaks`)**:
    A secret-dependent conditional branch at PC `16` (`taken := secret != 0#64`) emits distinct
    branch-direction and target-PC observations (`branchDir 16 false; pcFetch 22` vs
    `branchDir 16 true; pcFetch 48`), refuting `MicroArchTraceNonInterference`! -/
def negSecretBranchTrace (mobs : MicroArchObserver) (secret : BitVec 64) : List MicroArchEvent :=
  let taken := secret != 0#64
  let nextPc := if taken then 48 else 22
  mobs.observeTrace [.fetchPc 16, .branch 16 taken, .fetchPc nextPc]

theorem neg_secret_branch_pc_leaks (isa : MicroArchDitIsa)
    (ct : RALinkedCallee → MemAbiInitState → List CtLeakEvent) :
    let mobs := mkHardwareDitObserver isa ct
    negSecretBranchTrace mobs 0#64 ≠ negSecretBranchTrace mobs 1#64 ∧
    ¬ MicroArchTraceNonInterference (negSecretBranchTrace mobs) := by
  intro mobs
  have h0 : negSecretBranchTrace mobs 0#64 = [.pcFetch 16, .branchDir 16 false, .pcFetch 22] := rfl
  have h1 : negSecretBranchTrace mobs 1#64 = [.pcFetch 16, .branchDir 16 true, .pcFetch 48] := rfl
  have hne : negSecretBranchTrace mobs 0#64 ≠ negSecretBranchTrace mobs 1#64 := by
    rw [h0, h1]
    intro heq
    cases heq
  exact ⟨hne, fun hni => hne (hni 0#64 1#64)⟩

/-- **MicroArch Negative Control 3 (`neg_non_dit_div_leaks`)**:
    Executing variable-latency `UDIV`/`DIV` (`.varLatDiv`) on a secret operand (`1#64` vs
    `0x7fffffffffffffff#64`) is BOTH rejected fail-closed by the hardware DIT allowlist
    (`ditAllowlist .varLatDiv = false`) AND leaks the secret operand into the `MicroArchObserver`
    trace, refuting `MicroArchTraceNonInterference` across Intel DOITM, ARMv8.4-DIT, and RISC-V Zkt! -/
def negNonDitDivTrace (mobs : MicroArchObserver) (secret : BitVec 64) : List MicroArchEvent :=
  mobs.observeOpcodeStep 0 .varLatDiv secret

theorem neg_non_dit_div_leaks (isa : MicroArchDitIsa)
    (ct : RALinkedCallee → MemAbiInitState → List CtLeakEvent) :
    let mobs := mkHardwareDitObserver isa ct
    mobs.ditAllowlist .varLatDiv = false ∧
    mobs.ditAllowlist .varLatIdiv = false ∧
    mobs.ditAllowlist .varLatRem = false ∧
    negNonDitDivTrace mobs 1#64 ≠ negNonDitDivTrace mobs 0x7fffffffffffffff#64 ∧
    ¬ MicroArchTraceNonInterference (negNonDitDivTrace mobs) := by
  intro mobs
  have h0 : negNonDitDivTrace mobs 1#64 =
      [.pcFetch 0, .varLatTiming 0 .varLatDiv 1#64] := rfl
  have h1 : negNonDitDivTrace mobs 0x7fffffffffffffff#64 =
      [.pcFetch 0, .varLatTiming 0 .varLatDiv 0x7fffffffffffffff#64] := rfl
  have hne : negNonDitDivTrace mobs 1#64 ≠ negNonDitDivTrace mobs 0x7fffffffffffffff#64 := by
    rw [h0, h1]
    intro heq
    cases heq
  exact ⟨rfl, rfl, rfl, hne, fun hni => hne (hni 1#64 0x7fffffffffffffff#64)⟩

/-- **MicroArch Negative Control 4 (`neg_non_dit_allowlist_leaks_in_observeInstStep`)**:
    Demonstrates non-vacuity of `observeOpcodeStep` threading into `observeInstStep`:
    on a hypothetical non-DIT CPU where `.fixedMul` (`imulRR`) has data-dependent latency
    (`ditAllowlist .fixedMul = false`), executing `.base (.imulRR .rax .rdi)` on two states
    with identical PCs and identical architectural `instLeakEvents` (`[.fetchPc 0]`) STILL
    produces strictly diverging `observeInstStep` traces leaking secret `rdi` (`1#64` vs `2#64`)! -/
theorem neg_non_dit_allowlist_leaks_in_observeInstStep
    (isa : MicroArchDitIsa)
    (ct : RALinkedCallee → MemAbiInitState → List CtLeakEvent) :
    let mobsNoMulDit : MicroArchObserver :=
      { mkHardwareDitObserver isa ct with
        ditAllowlist := fun op => match op with | .fixedMul => false | _ => isHardwareDitAllowed op }
    let mkSt (secret : BitVec 64) : RALinkedState :=
      { regs := fun g => if g == .rdi then secret else 0#64
        flags := X86_64RegAllocSem.X86Flags.zero
        mem := fun _ => 0
        pc := 0, halted := false, retPc := 0#64, stackDepth := 0, peakStack := 0, callCount := 0 }
    instLeakEvents (.base (.imulRR .rax .rdi)) (mkSt 1#64) =
      instLeakEvents (.base (.imulRR .rax .rdi)) (mkSt 2#64) ∧
    mobsNoMulDit.observeInstStep (.base (.imulRR .rax .rdi)) (mkSt 1#64) ≠
      mobsNoMulDit.observeInstStep (.base (.imulRR .rax .rdi)) (mkSt 2#64) := by
  intro mobsNoMulDit mkSt
  refine ⟨rfl, ?_⟩
  have h1 : mobsNoMulDit.observeInstStep (.base (.imulRR .rax .rdi)) (mkSt 1#64) =
      [.pcFetch 0, .varLatTiming 0 .fixedMul 1#64] := rfl
  have h2 : mobsNoMulDit.observeInstStep (.base (.imulRR .rax .rdi)) (mkSt 2#64) =
      [.pcFetch 0, .varLatTiming 0 .fixedMul 2#64] := rfl
  rw [h1, h2]
  intro heq
  cases heq

end NobleLeakageContract

#print axioms NobleLeakageContract.observeTrace_full_eq_id
#print axioms NobleLeakageContract.taintAgree_and_callSiteCompatible_implies_pubEq
#print axioms NobleLeakageContract.composedLeakageEnv_to_ctContracts
#print axioms NobleLeakageContract.composed_leakage_sound
#print axioms NobleLeakageContract.neg_secret_to_public_callee_arg_rejected
#print axioms NobleLeakageContract.neg_hostile_all_public_evasion_rejected_rfl
#print axioms NobleLeakageContract.neg_differing_callee_trace_breaks_composition
#print axioms NobleLeakageContract.neg_leaky_callee_witness_fails_contract
#print axioms NobleLeakageContract.linkedInst_all_dit_allowed
#print axioms NobleLeakageContract.mkHardwareDitObserver_dit_discipline
#print axioms NobleLeakageContract.observeInstStep_eq_observeTrace_of_dit
#print axioms NobleLeakageContract.execMicroArchLogged_to_ctRun_and_trace
#print axioms NobleLeakageContract.ctRun_to_execMicroArchLogged
#print axioms NobleLeakageContract.dit_ct_program_microarch_noninterference
#print axioms NobleLeakageContract.dit_ct_composed_env_microarch_noninterference
#print axioms NobleLeakageContract.neg_secret_indexed_cacheline_leaks
#print axioms NobleLeakageContract.neg_secret_branch_pc_leaks
#print axioms NobleLeakageContract.neg_non_dit_div_leaks
#print axioms NobleLeakageContract.neg_non_dit_allowlist_leaks_in_observeInstStep
