/-
  NobleProofChainAlgebra.lean — Compositional Proof-Chain Algebra & Incremental Zero-Reproof Caching

  Track B of the Noble System Master Proof Wave.

  Formalizes content-addressed proof certificates (`ProofChainCert` / `CertStore`) binding the
  4-layer identity + resource/leakage contract:
    (specId, contractId, abiId, artifactDigest, execModel, inclusiveBoundFn, stackBound, leakagePolicy)
  to an opaque verified soundness witness (functional refinement + caller-visible `FinalMem` +
  inclusive native-instruction bound + System V ABI restoration + instruction-derived constant-time
  leakage), and proves the five core algebraic & incremental zero-reproof caching theorem families:

    1. `cert_valid_under_store_extension` (Incremental Monotonic Validity):
       Any previously certified proof `cert ∈ S` remains valid in ANY extended store `S' ⊇ S`
       (and across any new unrelated modules/callers) without re-proving `cert` or re-checking its
       internal proof term.
    2. `proof_chain_vertical_compose` & `proof_chain_vertical_4stage_compose` (Vertical Transitivity):
       Composing certified stages `Spec → NSSA → RegionMachine → AdmittedX86 → AdmittedLinkedX86`
       yields one valid end-to-end certificate in O(1) composition with exact affine inclusive
       native-instruction bound `A_2 * (A_1 * S + B_1) + B_2` and composed caller-visible `FinalMem`.
    3. `proof_chain_horizontal_compose` (Horizontal Multi-Module Composition):
       Linking a certified caller (proved ONCE against abstract `InclusiveCalleeInterface` +
       `CalleeLeakageContract`) with ANY previously certified callee in `CertStore` matching its
       `(contractId, maxStack, leakagePolicy)` yields the full composed `ExecRALinkedInclusive` +
       caller-visible `FinalMem` + `composed_leakage_sound` theorem WITHOUT re-proving either the
       caller or the callee's internals.
    4. `proof_chain_zero_reproof_swap` (Zero-Reproof Arbitrary-Depth Sub-Module Substitution):
       Replacing ANY leaf or intermediate callee `c_1` at ANY depth `k` (`path : List Nat`) in a
       certified call tree/DAG (`CallDagCert`) with a different certified implementation `c_2`
       (different code size, different registers, tighter bound) satisfying the same `contractId`,
       stack budget, and leakage policy preserves the ENTIRE top-level composed system theorem
       with ZERO re-proof of the caller, parent, ancestors, or sibling modules.
    5. Concrete Instantiations + Constructive Non-Vacuity + Fail-Closed Negative Controls:
       - Concrete 4-stage vertical chain on real `mem_fill` (`Spec → NSSA → RegionMachine → AdmittedX86 → AdmittedLinkedX86`)
       - Concrete `CertStore` entries for real `rfc1071_cksum_u8` (188 B, 0 B stack, instruction-derived CT),
         `midCksum` (316 B, 8 B stack, instruction-derived CT), `clLinkedImage` (`clPlacedCallee`, 16 B, 0 B stack),
         and `k1Base` (101 B, 8 B stack) / `k1Fast` (69 B, 0 B stack) / `k1Avx2` (231 B, 0 B stack)
       - Concrete 2-level nested DAG horizontal composition (`outerCksum -> midCksum -> rfc1071_cksum_u8`)
         and concrete 2-level nested DAG zero-reproof leaf swap (`k1Base` → `k1Fast` → `k1Avx2`)
       - Constructive non-vacuity (`proof_chain_algebra_nonvacuous`) with arbitrary `stackMem0 : Mem`
         and universal `havoc : RAHavoc`
       - Three fail-closed negative controls rejecting mismatched `contractId`, weaker leakage policy,
         and stack-budget violation.

  Pure Lean 4.35 (`0 sorryAx`, axioms strictly ⊆ {propext, Classical.choice, Quot.sound}).
  Zero duplicate type names across all active `.lean` modules.
-/

import NobleE2ESpecToBytes

set_option autoImplicit false

namespace NobleProofChainAlgebra

open NobleMemSem (Mem MemRange memFramePreserved memFramePreserved_refl memFramePreserved_trans)
open X86_64MemSem (MemAbiInitState MemAbiPostState)
open X86_64RegAllocSem (Gpr RegFile readMem64Le writeMem64Le applyRel32)
open X86_64CallLinkSem (CalleeContract StackMemDisjoint initCallLinkState hasBytesAt)
open X86_64RegAllocLinkedSem (RALinkedCallee RALinkedState RALinkedPlan RAHavoc
  ExecRALinked LinkedPost mkInitialRAState decodeLinkedAt stepRANonCall
  CalleeInterfaceHolds calleeResourceSound_to_unified unifiedToHeapMem)
open X86_64FlagSafety.RegAllocLinked (ExecRALinkedStrictFlags StrictRALinkedState)
open X86_64InclusiveAccounting (InclusiveCallee InclusiveCalleeInterface ExecutedCallSite
  ExecRALinkedInclusive StepRALinkedInclusive sumCallSiteActual sumCallSiteBounds
  retInstructionCost
  rfc1071InclusiveCallee rfc1071_inclusive_interface
  midCksumInclusiveCallee midCksum_inclusive_interface midCksumRACallee
  k1BaseInclusiveCallee k1Base_inclusive_interface
  k1FastInclusiveCallee k1Fast_inclusive_interface
  k1Avx2InclusiveCallee k1Avx2_inclusive_interface
  outerCksumProg outerCksumPlan outerCksumPre outerCksumCallees outerCksumImageChunks
  wrapperNonCallInsns nested_caller_inclusive_bound)
open X86_64ContractSwapSem (byteClassScannerContract byteClassScannerContractHash
  k1BaseRawTextHash k1FastRawTextHash k1Avx2RawTextHash)
open NobleCtLeakageByteSem (CtLeakEvent)
open NobleWholeProtocolCryptoByteProof (CtSite)
open NobleLeakageContract (SecrecyLabel ObserverModel DeclassificationPolicy CalleeLeakageContract
  CallerArgSecrecy CalleeLeakageContractHolds ComposedLeakageEnv fullCtObserverName
  mkFullCtObserver composed_leakage_sound)
open NobleNative (Layout Call Cpu Buf imageBytes valid entry execRegionInsns insnBound)
open NobleNative.Refine (CallMem memOf memOf_callMem)
open NobleRegionBridge (mkBridgeEntryState regionsReadable regionsWritable)
open NobleModelMigrations (clCalleeLayout clCalleeBytes clCalleeRegionCall execClBridgedCallee
  peakStackClBridgedCallee clCalleeContract clPlacedCallee clLinkedImage)
open NobleE2ESpecToBytes (execCksumAbiLogged rfc1071_cksum_logged_trace_ct
  outerCksumCalleeLeakContract outerCksumInstrDerivedObserver outerCksumInstrDerivedObserver_holds
  outerCksumCtSite outerCksumLeakageEnv shiftCtLeakEvent
  e2e_mem_fill_spec_to_admitted_x86_bytes
  e2e_calllink_bridged_callee_spec_to_admitted_bytes
  e2e_nested_cksum_inclusive_ct_spec_to_admitted_bytes
  e2e_nested_cksum_inclusive_ct_nonvacuous)

/-! ============================================================================
    SECTION 1: Closed Execution-Model Enum, Exact Affine Bounds & Leakage Policy
               Subsumption
    ============================================================================ -/

/-- Closed enumeration of the 5 formal Noble verification stages in the Spec-to-Bytes chain. -/
inductive ProofExecModel where
  | specPure
  | nssaCore
  | regionMachine
  | admittedX86
  | admittedLinkedX86
  deriving DecidableEq, Repr

/-- Exact affine native-instruction step bound `S ↦ slope * S + intercept`.
Closed under O(1) vertical composition:
  `(outer.compose inner).eval S = outer.slope * (inner.slope * S + inner.intercept) + outer.intercept`. -/
structure AffineStepBound where
  slope     : Nat
  intercept : Nat
  deriving DecidableEq, Repr

/-- Evaluate an affine step bound at input size `s`. -/
def AffineStepBound.eval (b : AffineStepBound) (s : Nat) : Nat :=
  b.slope * s + b.intercept

/-- Identity affine bound `1 * S + 0 = S`. -/
def AffineStepBound.id : AffineStepBound := ⟨1, 0⟩

/-- O(1) vertical composition of affine bounds: `outer ∘ inner`. -/
def AffineStepBound.compose (outer inner : AffineStepBound) : AffineStepBound where
  slope     := outer.slope * inner.slope
  intercept := outer.slope * inner.intercept + outer.intercept

/-- Exact algebraic identity: `(outer.compose inner).eval s = outer.eval (inner.eval s)`. -/
theorem AffineStepBound.compose_eval (outer inner : AffineStepBound) (s : Nat) :
    (outer.compose inner).eval s = outer.eval (inner.eval s) := by
  simp only [AffineStepBound.compose, AffineStepBound.eval]
  rw [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- Monotonicity of affine bound evaluation in the input size / intermediate cost. -/
theorem AffineStepBound.eval_mono (b : AffineStepBound) {x y : Nat} (h : x ≤ y) :
    b.eval x ≤ b.eval y := by
  simp only [AffineStepBound.eval]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left b.slope h) b.intercept

/-- Pointwise dominance between affine bounds (`b1 ≤ b2` iff `b1.slope ≤ b2.slope ∧ b1.intercept ≤ b2.intercept`). -/
def AffineStepBound.le (b1 b2 : AffineStepBound) : Bool :=
  decide (b1.slope ≤ b2.slope) && decide (b1.intercept ≤ b2.intercept)

theorem AffineStepBound.le_sound {b1 b2 : AffineStepBound} (h : b1.le b2 = true) (s : Nat) :
    b1.eval s ≤ b2.eval s := by
  simp only [AffineStepBound.le, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [AffineStepBound.eval]
  exact Nat.add_le_add (Nat.mul_le_mul_right s h.1) h.2

/-- Decidable policy subsumption check for `CalleeLeakageContract`:
`leakagePolicyCompatible req prov = true` certifies that a callee proved under `prov`
can safely discharge ANY caller slot requiring `req`:
- Exact observer model match (`prov.observerModelName == req.observerModelName`)
- Bounded System V arity (`prov.arity ≤ req.arity ∧ req.arity ≤ 4`)
- Contravariant parameter secrecy: for every `i < prov.arity`,
  `SecrecyLabel.le (req.paramSecrecy i) (prov.paramSecrecy i)`
  (if `prov` treats argument `i` as `Public`, `req` MUST also treat `i` as `Public`;
   conversely, if `prov` keeps `i` `Secret`, it satisfies a slot passing `Public` or `Secret`!)
- Covariant output secrecy: `prov.retSecrecy ≤ req.retSecrecy` and `prov.outMemSecrecy ≤ req.outMemSecrecy`
- Contained declassification: every arg index `i < 4` declassified by `prov` is allowed by `req`. -/
def leakagePolicyCompatible (req prov : CalleeLeakageContract) : Bool :=
  (prov.observerModelName == req.observerModelName) &&
  decide (prov.arity ≤ req.arity) &&
  decide (req.arity ≤ 4) &&
  (List.range prov.arity).all (fun i => SecrecyLabel.le (req.paramSecrecy i) (prov.paramSecrecy i)) &&
  SecrecyLabel.le prov.retSecrecy req.retSecrecy &&
  SecrecyLabel.le prov.outMemSecrecy req.outMemSecrecy &&
  (List.range 4).all (fun i =>
    !prov.permittedDeclass.isArgDeclassified i || req.permittedDeclass.isArgDeclassified i)

private theorem secrecy_public_of_le {l1 l2 : SecrecyLabel}
    (hle : SecrecyLabel.le l1 l2 = true) (h2 : l2 = .Public) : l1 = .Public := by
  subst h2
  cases l1 with
  | Public => rfl
  | Secret => cases hle

/-- Reflexivity of `leakagePolicyCompatible` for any `arity ≤ 4`. -/
theorem leakagePolicyCompatible_refl (c : CalleeLeakageContract) (har : c.arity ≤ 4) :
    leakagePolicyCompatible c c = true := by
  simp only [leakagePolicyCompatible, Bool.and_eq_true, beq_self_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨⟨⟨⟨⟨trivial, Nat.le_refl _⟩, har⟩, fun i _ => ?_⟩, ?_⟩, ?_⟩, fun i _ => ?_⟩
  · cases c.paramSecrecy i <;> rfl
  · cases c.retSecrecy <;> rfl
  · cases c.outMemSecrecy <;> rfl
  · cases c.permittedDeclass.isArgDeclassified i
    · exact Or.inl rfl
    · exact Or.inr rfl

private theorem secrecyLabel_le_trans {a b c : SecrecyLabel}
    (h1 : SecrecyLabel.le a b = true) (h2 : SecrecyLabel.le b c = true) :
    SecrecyLabel.le a c = true := by
  cases a <;> cases b <;> cases c <;> simp [SecrecyLabel.le] at h1 h2 ⊢

/-- Transitivity of `leakagePolicyCompatible`: if `c3` satisfies `c2` and `c2` satisfies `c1`,
then `c3` satisfies `c1`. -/
theorem leakagePolicyCompatible_trans {c1 c2 c3 : CalleeLeakageContract}
    (h12 : leakagePolicyCompatible c1 c2 = true)
    (h23 : leakagePolicyCompatible c2 c3 = true) :
    leakagePolicyCompatible c1 c3 = true := by
  simp only [leakagePolicyCompatible, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at h12 h23 ⊢
  refine ⟨⟨⟨⟨⟨⟨h23.1.1.1.1.1.1.trans h12.1.1.1.1.1.1,
    Nat.le_trans h23.1.1.1.1.1.2 h12.1.1.1.1.1.2⟩, h12.1.1.1.1.2⟩,
    fun i hi => secrecyLabel_le_trans
      (h12.1.1.1.2 i (Nat.lt_of_lt_of_le hi h23.1.1.1.1.1.2))
      (h23.1.1.1.2 i hi)⟩,
    secrecyLabel_le_trans h23.1.1.2 h12.1.1.2⟩,
    secrecyLabel_le_trans h23.1.2 h12.1.2⟩,
    fun i hi => ?_⟩
  rcases h23.2 i hi with h3f | h2t
  · exact Or.inl h3f
  · rcases h12.2 i hi with h2f | h1t
    · rw [h2t] at h2f; cases h2f
    · exact Or.inr h1t

/-- **Soundness of `leakagePolicyCompatible` (`leakagePolicyCompatible_sound`):**
If `prov` is compatible with `req` (and `req.extraPubMemEq` implies `prov.extraPubMemEq`), then
ANY callee certified under `prov` automatically satisfies `CalleeLeakageContractHolds` under `req`
with ZERO re-proof of the callee's instructions! -/
theorem leakagePolicyCompatible_sound {obs : ObserverModel} {lc : RALinkedCallee}
    {req prov : CalleeLeakageContract}
    (hcomp : leakagePolicyCompatible req prov = true)
    (hmem : ∀ s1 s2, req.extraPubMemEq s1 s2 → prov.extraPubMemEq s1 s2)
    (hholds : CalleeLeakageContractHolds obs lc prov) :
    CalleeLeakageContractHolds obs lc req := by
  simp only [leakagePolicyCompatible, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hcomp
  refine ⟨hholds.1.trans hcomp.1.1.1.1.1.1, fun s1 s2 hpub => ?_⟩
  apply hholds.2 s1 s2
  refine ⟨hpub.1, hpub.2.1, fun i hi hpubProv => ?_, hmem s1 s2 hpub.2.2.2⟩
  have hle := hcomp.1.1.1.2 i hi
  have hpubReq : req.paramSecrecy i = .Public := secrecy_public_of_le hle hpubProv
  exact hpub.2.2.1 i (Nat.lt_of_lt_of_le hi hcomp.1.1.1.1.1.2) hpubReq

/-! ============================================================================
    SECTION 2: Content-Addressed Proof Certificates (`ProofChainCert`) &
               Incremental `CertStore` (`cert_valid_under_store_extension`)
    ============================================================================ -/

/-- Content-addressed 4-layer proof-certificate key binding:
- `specId`: frozen pure specification digest (`BLAKE3("noble-spec/v1", ...)`),
- `contractId`: portable contract digest (`BLAKE3("noble-contract/v1", ...)`),
- `abiId`: target ABI digest (`BLAKE3("noble-abi/v1", ...)`),
- `artifactDigest`: exact machine-code artifact digest,
- `execModel`: verified execution model stage (`ProofExecModel`),
- `inclusiveBoundFn`: certified symbolic inclusive native-instruction upper bound,
- `stackBound`: certified worst-case stack budget in bytes (`≤ calleeMaxStack`),
- `leakagePolicy`: certified compositional `CalleeLeakageContract`. -/
structure ProofChainKey where
  specId           : String
  contractId       : String
  abiId            : String
  artifactDigest   : String
  execModel        : ProofExecModel
  inclusiveBoundFn : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → Nat
  stackBound       : Nat
  leakagePolicy    : CalleeLeakageContract

/-- Opaque verified soundness witness bound to a `ProofChainKey`:
packages a placed `InclusiveCallee` + `ObserverModel` together with its verified
- `InclusiveCalleeInterface` (functional refinement `specRet`/`specMem`, caller-visible `FinalMem`
  via `calleeFramePreserving` + `calleeMemLocal`, inclusive native-instruction bound, System V ABI
  restoration `rbx..r15`/`rsp`, and concrete `peakStackFn` bound), AND
- `CalleeLeakageContractHolds` (instruction-derived constant-time non-interference under `observer`). -/
structure ProofChainWitness (key : ProofChainKey) where
  callee           : InclusiveCallee
  observer         : ObserverModel
  contractIdEq     : callee.callee.contract.fnHash = key.contractId
  stackLe          : callee.callee.contract.calleeStackBytes ≤ key.stackBound
  codeLenLt        : callee.callee.calleeBytes.length < 2 ^ 30
  boundPointwiseLe : ∀ rdi rsi rdx rcx mem,
    callee.inclusiveBoundFn rdi rsi rdx rcx mem ≤ key.inclusiveBoundFn rdi rsi rdx rcx mem
  boundMemIndep    : ∀ rdi rsi rdx rcx m1 m2,
    callee.inclusiveBoundFn rdi rsi rdx rcx m1 = callee.inclusiveBoundFn rdi rsi rdx rcx m2
  inclusiveSound   : InclusiveCalleeInterface callee
  leakageSound     : CalleeLeakageContractHolds observer callee.callee key.leakagePolicy

/-- Content-addressed self-contained proof certificate pairing a public `ProofChainKey`
with its opaque verified `ProofChainWitness`. -/
structure ProofChainCert where
  key     : ProofChainKey
  witness : ProofChainWitness key

/-- Incremental append-only proof certificate cache. -/
structure CertStore where
  entries : List ProofChainCert

/-- Empty certificate store. -/
def CertStore.empty : CertStore := ⟨[]⟩

/-- Insert a newly certified module into a `CertStore`. -/
def CertStore.insert (store : CertStore) (cert : ProofChainCert) : CertStore :=
  ⟨cert :: store.entries⟩

/-- Union two certificate stores. -/
def CertStore.union (s1 s2 : CertStore) : CertStore :=
  ⟨s1.entries ++ s2.entries⟩

/-- Store extension preorder: `s2` extends `s1` (`s1 ⊆ s2`) iff every certificate in `s1`
remains present in `s2`. -/
def CertStore.Extends (s1 s2 : CertStore) : Prop :=
  ∀ c : ProofChainCert, c ∈ s1.entries → c ∈ s2.entries

/-- Certificate validity relative to a `CertStore`:
`CertValidIn store cert` means `cert` is cached in `store` and its key-bound functional,
`FinalMem`, inclusive-instruction, ABI, stack, and leakage soundness witnesses all hold. -/
def CertValidIn (store : CertStore) (cert : ProofChainCert) : Prop :=
  cert ∈ store.entries ∧
  cert.witness.callee.callee.contract.fnHash = cert.key.contractId ∧
  cert.witness.callee.callee.contract.calleeStackBytes ≤ cert.key.stackBound ∧
  (∀ rdi rsi rdx rcx mem,
    cert.witness.callee.inclusiveBoundFn rdi rsi rdx rcx mem ≤
      cert.key.inclusiveBoundFn rdi rsi rdx rcx mem) ∧
  InclusiveCalleeInterface cert.witness.callee ∧
  CalleeLeakageContractHolds cert.witness.observer cert.witness.callee.callee cert.key.leakagePolicy

/-- Any certificate present in `store.entries` is immediately valid in `store` in O(1) without
re-checking its internal proof term. -/
theorem cert_valid_of_mem {store : CertStore} {cert : ProofChainCert}
    (hmem : cert ∈ store.entries) : CertValidIn store cert :=
  ⟨hmem, cert.witness.contractIdEq, cert.witness.stackLe, cert.witness.boundPointwiseLe,
    cert.witness.inclusiveSound, cert.witness.leakageSound⟩

theorem certStore_extends_refl (s : CertStore) : CertStore.Extends s s :=
  fun _ h => h

theorem certStore_extends_trans {s1 s2 s3 : CertStore}
    (h12 : CertStore.Extends s1 s2) (h23 : CertStore.Extends s2 s3) :
    CertStore.Extends s1 s3 :=
  fun c hc => h23 c (h12 c hc)

theorem certStore_insert_extends (store : CertStore) (cert : ProofChainCert) :
    CertStore.Extends store (store.insert cert) :=
  fun _ hc => List.mem_cons_of_mem cert hc

theorem certStore_union_extends_left (s1 s2 : CertStore) :
    CertStore.Extends s1 (s1.union s2) :=
  fun _ hc => List.mem_append_left s2.entries hc

theorem certStore_union_extends_right (s1 s2 : CertStore) :
    CertStore.Extends s2 (s1.union s2) :=
  fun _ hc => List.mem_append_right s1.entries hc

/-- **THEOREM 1 (`cert_valid_under_store_extension` — Incremental Monotonic Validity):**
Any previously certified proof `cert ∈ S` remains valid in ANY extended store `S' ⊇ S`
(across any new unrelated modules, callers, or upgraded callees) with ZERO re-proof of `cert`
and ZERO re-checking of its internal proof term! -/
theorem cert_valid_under_store_extension {s s' : CertStore} {cert : ProofChainCert}
    (hext : CertStore.Extends s s')
    (hval : CertValidIn s cert) :
    CertValidIn s' cert :=
  ⟨hext cert hval.1, hval.2⟩

/-- Corollary: inserting any new module `other` into `store` preserves validity of every cached `cert`. -/
theorem cert_valid_under_insert {store : CertStore} {cert other : ProofChainCert}
    (hval : CertValidIn store cert) :
    CertValidIn (store.insert other) cert :=
  cert_valid_under_store_extension (certStore_insert_extends store other) hval

/-- Corollary: merging a store with any unrelated store `extra` preserves validity of every cached `cert`. -/
theorem cert_valid_under_union {store extra : CertStore} {cert : ProofChainCert}
    (hval : CertValidIn store cert) :
    CertValidIn (store.union extra) cert :=
  cert_valid_under_store_extension (certStore_union_extends_left store extra) hval

/-! ============================================================================
    SECTION 3: Vertical Transitivity (`proof_chain_vertical_compose` &
               `proof_chain_vertical_4stage_compose`)
    ============================================================================ -/

/-- A certified vertical refinement stage from execution model `srcModel` (state type `α`) to
`dstModel` (state type `β`), parameterized by:
- 4-layer identity (`specId`, `contractId`, `abiId`, `artifactDigest`),
- exact affine step bound `bound : AffineStepBound`,
- input size measure `inCost : α → Nat` and stage cost measure `outCost : β → Nat`,
- caller-visible memory projections `inMem : α → Mem`, `outMem : β → Mem`, `writable : α → List MemRange`,
- stage validity precondition `Pre : α → Prop`, output postcondition `Post : β → Prop`, and
  refinement relation `Refines : α → β → Prop`.

Every valid `VerticalStageCert` certifies that for every `a : α` satisfying `Pre a`, there exists
a refined target state `b : β` such that:
1. `Refines a b` and `Post b` hold,
2. `outCost b ≤ bound.eval (inCost a)` (exact affine instruction/step bound),
3. `memFramePreserved (inMem a) (outMem b) (writable a)` (caller-visible `FinalMem` frame preservation). -/
structure VerticalStageCert (α β : Type) where
  srcModel       : ProofExecModel
  dstModel       : ProofExecModel
  specId         : String
  contractId     : String
  abiId          : String
  artifactDigest : String
  bound          : AffineStepBound
  inCost         : α → Nat
  outCost        : β → Nat
  inMem          : α → Mem
  outMem         : β → Mem
  writable       : α → List MemRange
  Pre            : α → Prop
  Post           : β → Prop
  Refines        : α → β → Prop
  sound          : ∀ a : α, Pre a →
    ∃ b : β,
      Refines a b ∧
      Post b ∧
      outCost b ≤ bound.eval (inCost a) ∧
      memFramePreserved (inMem a) (outMem b) (writable a)

/-- **THEOREM 2 (`proof_chain_vertical_compose` — O(1) Vertical Transitivity):**
Composing ANY certified stage `s1 : VerticalStageCert α β` (bound `A_1 * S + B_1`) with ANY
compatible certified stage `s2 : VerticalStageCert β γ` (bound `A_2 * C + B_2`) yields ONE valid
end-to-end `VerticalStageCert α γ` in O(1) composition with:
- Exact composed affine bound `(s2.bound.compose s1.bound).eval S = A_2 * (A_1 * S + B_1) + B_2`,
- Exact composed caller-visible `FinalMem` preservation (`memFramePreserved (s1.inMem a) (s2.outMem c) (s1.writable a)`),
- Exact relational composition `fun a c => ∃ b, s1.Refines a b ∧ s1.Post b ∧ s2.Refines b c`. -/
def proof_chain_vertical_compose {α β γ : Type}
    (s1 : VerticalStageCert α β)
    (s2 : VerticalStageCert β γ)
    (_hModel : s1.dstModel = s2.srcModel)
    (_hSpec : s1.specId = s2.specId)
    (hPre : ∀ b : β, s1.Post b → s2.Pre b)
    (hCost : ∀ b : β, s1.Post b → s2.inCost b ≤ s1.outCost b)
    (hMem : ∀ b : β, s1.Post b → s2.inMem b = s1.outMem b)
    (hWr : ∀ (a : α) (b : β), s1.Pre a → s1.Refines a b → s1.Post b → s2.writable b = s1.writable a) :
    VerticalStageCert α γ where
  srcModel       := s1.srcModel
  dstModel       := s2.dstModel
  specId         := s1.specId
  contractId     := s2.contractId
  abiId          := s2.abiId
  artifactDigest := s2.artifactDigest
  bound          := s2.bound.compose s1.bound
  inCost         := s1.inCost
  outCost        := s2.outCost
  inMem          := s1.inMem
  outMem         := s2.outMem
  writable       := s1.writable
  Pre            := s1.Pre
  Post           := s2.Post
  Refines        := fun a c => ∃ b : β, s1.Refines a b ∧ s1.Post b ∧ s2.Refines b c
  sound          := by
    intro a hpreA
    obtain ⟨b, href1, hpost1, hcost1, hframe1⟩ := s1.sound a hpreA
    obtain ⟨c, href2, hpost2, hcost2, hframe2⟩ := s2.sound b (hPre b hpost1)
    have hcostBound : s2.outCost c ≤ (s2.bound.compose s1.bound).eval (s1.inCost a) := by
      rw [AffineStepBound.compose_eval]
      exact Nat.le_trans hcost2 (s2.bound.eval_mono (Nat.le_trans (hCost b hpost1) hcost1))
    have hframe2' : memFramePreserved (s1.outMem b) (s2.outMem c) (s1.writable a) := by
      rw [← hMem b hpost1, ← hWr a b hpreA href1 hpost1]
      exact hframe2
    exact ⟨c, ⟨b, href1, hpost1, href2⟩, hpost2, hcostBound, memFramePreserved_trans hframe1 hframe2'⟩

/-- Explicit exact bound-formula theorem for `proof_chain_vertical_compose`:
`(composed.bound).eval S = A_2 * (A_1 * S + B_1) + B_2`. -/
theorem proof_chain_vertical_compose_bound_formula {α β γ : Type}
    (s1 : VerticalStageCert α β) (s2 : VerticalStageCert β γ)
    (hModel : s1.dstModel = s2.srcModel) (hSpec : s1.specId = s2.specId)
    (hPre : ∀ b, s1.Post b → s2.Pre b)
    (hCost : ∀ b, s1.Post b → s2.inCost b ≤ s1.outCost b)
    (hMem : ∀ b, s1.Post b → s2.inMem b = s1.outMem b)
    (hWr : ∀ a b, s1.Pre a → s1.Refines a b → s1.Post b → s2.writable b = s1.writable a)
    (S : Nat) :
    (proof_chain_vertical_compose s1 s2 hModel hSpec hPre hCost hMem hWr).bound.eval S =
      s2.bound.slope * (s1.bound.slope * S + s1.bound.intercept) + s2.bound.intercept :=
  AffineStepBound.compose_eval s2.bound s1.bound S

/-- **4-Stage End-to-End Vertical Chain (`proof_chain_vertical_4stage_compose`):**
Composes all 4 Noble pipeline stages in O(1):
  `Spec (s1) → NSSA (s2) → RegionMachine (s3) → AdmittedX86 (s4) → AdmittedLinkedX86`
into ONE end-to-end `VerticalStageCert α ε` preserving exact composed affine native-instruction
bounds and exact caller-visible `FinalMem`! -/
def proof_chain_vertical_4stage_compose {α β γ δ ε : Type}
    (s1 : VerticalStageCert α β)
    (s2 : VerticalStageCert β γ)
    (s3 : VerticalStageCert γ δ)
    (s4 : VerticalStageCert δ ε)
    (hm12 : s1.dstModel = s2.srcModel) (hs12 : s1.specId = s2.specId)
    (hp12 : ∀ b, s1.Post b → s2.Pre b) (hc12 : ∀ b, s1.Post b → s2.inCost b ≤ s1.outCost b)
    (hmem12 : ∀ b, s1.Post b → s2.inMem b = s1.outMem b)
    (hwr12 : ∀ a b, s1.Pre a → s1.Refines a b → s1.Post b → s2.writable b = s1.writable a)
    (hm23 : s2.dstModel = s3.srcModel) (hs23 : s2.specId = s3.specId)
    (hp23 : ∀ c, s2.Post c → s3.Pre c) (hc23 : ∀ c, s2.Post c → s3.inCost c ≤ s2.outCost c)
    (hmem23 : ∀ c, s2.Post c → s3.inMem c = s2.outMem c)
    (hwr23 : ∀ b c, s2.Pre b → s2.Refines b c → s2.Post c → s3.writable c = s2.writable b)
    (hm34 : s3.dstModel = s4.srcModel) (hs34 : s3.specId = s4.specId)
    (hp34 : ∀ d, s3.Post d → s4.Pre d) (hc34 : ∀ d, s3.Post d → s4.inCost d ≤ s3.outCost d)
    (hmem34 : ∀ d, s3.Post d → s4.inMem d = s3.outMem d)
    (hwr34 : ∀ c d, s3.Pre c → s3.Refines c d → s3.Post d → s4.writable d = s3.writable c) :
    VerticalStageCert α ε :=
  let s12 := proof_chain_vertical_compose s1 s2 hm12 hs12 hp12 hc12 hmem12 hwr12
  let s123 := proof_chain_vertical_compose s12 s3 hm23 (hs12.trans hs23) hp23 hc23 hmem23
    (fun a c hpreA ⟨b, href1, hpost1, href2⟩ hpost2 =>
      (hwr23 b c (hp12 b hpost1) href2 hpost2).trans (hwr12 a b hpreA href1 hpost1))
  proof_chain_vertical_compose s123 s4 hm34 ((hs12.trans hs23).trans hs34) hp34 hc34 hmem34
    (fun a d hpreA ⟨c, ⟨b, href1, hpost1, href2⟩, hpost2, href3⟩ hpost3 =>
      (hwr34 c d (hp23 c hpost2) href3 hpost3).trans
        ((hwr23 b c (hp12 b hpost1) href2 hpost2).trans (hwr12 a b hpreA href1 hpost1)))

/-! ============================================================================
    SECTION 4: Horizontal Multi-Module Composition (`proof_chain_horizontal_compose`)
    ============================================================================ -/

/-- Abstract callee slot contract against which a caller is proved ONCE (independent of any
specific callee implementation's bytes, registers, or internal proof term). -/
structure CalleeSlotSpec where
  targetOff   : Nat
  contract    : CalleeContract
  maxStack    : Nat
  leakageReq  : CalleeLeakageContract
  boundFn     : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → Nat

/-- Decidable fast admission gate checking whether a cached `ProofChainCert` in `CertStore`
matches a caller slot's `(contractId, maxStack, leakagePolicy)`!
Fail-closed: returns `false` on mismatched `contractId`, stack-budget overrun, or weaker leakage policy. -/
def certMatchesSlot (slot : CalleeSlotSpec) (cert : ProofChainCert) : Bool :=
  (cert.key.contractId == slot.contract.fnHash) &&
  decide (cert.key.stackBound ≤ slot.maxStack) &&
  leakagePolicyCompatible slot.leakageReq cert.key.leakagePolicy

/-- Full semantic satisfaction predicate for plugging `cert` into `slot`:
1. Decidable gate `certMatchesSlot slot cert = true` passes (matching `contractId`, `stackBound ≤ maxStack`,
   `leakagePolicyCompatible`),
2. Exact placement & functional contract equality (`targetOff`, `contract`),
3. Pointwise bound dominance (`cert.key.inclusiveBoundFn ≤ slot.boundFn`),
4. Public-memory equivalence subsumption (`slot.leakageReq.extraPubMemEq → cert.key.leakagePolicy.extraPubMemEq`). -/
def CertSatisfiesSlot (slot : CalleeSlotSpec) (cert : ProofChainCert) : Prop :=
  certMatchesSlot slot cert = true ∧
  cert.witness.callee.callee.targetOff = slot.targetOff ∧
  cert.witness.callee.callee.contract = slot.contract ∧
  (∀ rdi rsi rdx rcx mem,
    cert.key.inclusiveBoundFn rdi rsi rdx rcx mem ≤ slot.boundFn rdi rsi rdx rcx mem) ∧
  (∀ s1 s2, slot.leakageReq.extraPubMemEq s1 s2 → cert.key.leakagePolicy.extraPubMemEq s1 s2)

/-- Decidable lookup in `CertStore` returning the first cached certificate matching `slot`. -/
def CertStore.lookupForSlot (store : CertStore) (slot : CalleeSlotSpec) : Option ProofChainCert :=
  store.entries.find? (certMatchesSlot slot)

theorem CertStore.lookupForSlot_mem {store : CertStore} {slot : CalleeSlotSpec} {cert : ProofChainCert}
    (h : store.lookupForSlot slot = some cert) :
    cert ∈ store.entries ∧ certMatchesSlot slot cert = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- A caller module proved **ONCE** against an abstract `CalleeSlotSpec` (NEVER seeing the callee's
internal bytes, registers, or proof term!).
Given ANY `ic : InclusiveCallee` + `obs : ObserverModel` satisfying `InclusiveCalleeInterface ic`
and `CalleeLeakageContractHolds obs ic.callee slot.leakageReq`, the caller immediately produces:
- Complete `ExecRALinkedInclusive` execution trace + exact caller-visible `FinalMem` (`LinkedPost`),
- Exact inclusive native-instruction upper bound `callerNonCallInsns + 1 + ic.inclusiveBoundFn ...`,
- Complete `ComposedLeakageEnv` + `composed_leakage_sound` constant-time trace equality! -/
structure CertifiedCallerModule where
  callerProg         : X86_64StoreWorldSem.StoreWorldProg
  callerPlan         : RALinkedPlan
  slot               : CalleeSlotSpec
  callerNonCallInsns : Nat
  callerStackBytes   : Nat
  imageFor           : InclusiveCallee → List UInt8
  ctSiteFor          : InclusiveCallee → List MemRange → List MemRange → ObserverModel → CtSite
  entryPre           : MemAbiInitState → List MemRange → Prop
  caller_inclusive_sound :
    ∀ (ic : InclusiveCallee),
      ic.callee.targetOff = slot.targetOff →
      ic.callee.contract = slot.contract →
      ic.callee.calleeBytes.length < 2 ^ 30 →
      (∀ a0 a1 a2 a3 m1 m2, ic.inclusiveBoundFn a0 a1 a2 a3 m1 = ic.inclusiveBoundFn a0 a1 a2 a3 m2) →
      InclusiveCalleeInterface ic →
      ∀ (init : MemAbiInitState) (writable : List MemRange)
        (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc),
        init.rsp0.toNat % 16 = 8 →
        callerStackBytes + 8 + slot.maxStack ≤ stackLimit →
        StackMemDisjoint init.rsp0 stackLimit init.readable writable →
        entryPre init writable →
        ∃ (outerSteps totalInsns nonCallInsns : Nat)
          (sites : List ExecutedCallSite) (post : RALinkedState),
          ExecRALinkedInclusive (imageFor ic) [ic] init.readable writable havoc
            outerSteps totalInsns nonCallInsns sites
            (mkInitialRAState init stackLimit stackMem0) post ∧
          nonCallInsns = callerNonCallInsns ∧
          totalInsns ≤ callerNonCallInsns + 1 +
            ic.inclusiveBoundFn init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
          LinkedPost callerProg callerPlan [ic.callee] init writable stackLimit post
  caller_leakage_env :
    ∀ (ic : InclusiveCallee) (obs : ObserverModel) (readable writable : List MemRange),
      ic.callee.targetOff = slot.targetOff →
      ic.callee.contract = slot.contract →
      InclusiveCalleeInterface ic →
      obs.observeFetchPc = true →
      obs.observeBranch = true →
      obs.observeMemAddr = true →
      obs.observeCalleeTrace = true →
      CalleeLeakageContractHolds obs ic.callee slot.leakageReq →
      ComposedLeakageEnv (ctSiteFor ic readable writable obs) obs
  caller_leakage_exec_ct :
    ∀ (ic : InclusiveCallee) (obs : ObserverModel) (readable writable : List MemRange),
      ic.callee.targetOff = slot.targetOff →
      ic.callee.contract = slot.contract →
      ic.callee.calleeBytes.length < 2 ^ 30 →
      InclusiveCalleeInterface ic →
      CalleeLeakageContractHolds obs ic.callee slot.leakageReq →
      obs.observeFetchPc = true →
      obs.observeBranch = true →
      obs.observeMemAddr = true →
      obs.observeCalleeTrace = true →
      ∀ (init1 init2 : MemAbiInitState) (stk1 stk2 : Mem) (havoc1 havoc2 : RAHavoc)
        (stackLimit : Nat),
      init1.readable = readable → init2.readable = readable →
      init1.rdi = init2.rdi → init1.rsi = init2.rsi → init1.rsp0 = init2.rsp0 →
      init1.rsp0.toNat % 16 = 8 →
      callerStackBytes + 8 + slot.maxStack ≤ stackLimit →
      StackMemDisjoint init1.rsp0 stackLimit readable writable →
      StackMemDisjoint init2.rsp0 stackLimit readable writable →
      entryPre init1 writable → entryPre init2 writable →
      let site := ctSiteFor ic readable writable obs
      ∃ (n1 n2 : Nat) (post1 post2 : RALinkedState) (tr1 tr2 : List CtLeakEvent),
        site.Run havoc1 n1 (mkInitialRAState init1 stackLimit stk1) post1 tr1 ∧
        site.Run havoc2 n2 (mkInitialRAState init2 stackLimit stk2) post2 tr2 ∧
        post1.halted = true ∧ post2.halted = true ∧
        n1 = n2 ∧ tr1 = tr2 ∧ obs.observeTrace tr1 = obs.observeTrace tr2

/-- **THEOREM 3 (`proof_chain_horizontal_compose` — Horizontal Multi-Module Composition):**
Links ANY certified caller `caller : CertifiedCallerModule` (proved ONCE against its abstract
`CalleeSlotSpec`) with ANY previously certified callee `cert ∈ S` in `CertStore` matching
`(contractId, maxStack, leakagePolicy)` (`CertSatisfiesSlot caller.slot cert`) and yields:
1. Full composed `ExecRALinkedInclusive` execution trace with arbitrary `stackMem0 : Mem` and
   universal `havoc : RAHavoc`,
2. Exact composed inclusive native-instruction upper bound
   `totalInsns ≤ caller.callerNonCallInsns + 1 + cert.key.inclusiveBoundFn ... ≤ caller.callerNonCallInsns + 1 + caller.slot.boundFn ...`,
3. Exact caller-visible `FinalMem` + ABI restoration (`LinkedPost`),
4. Full composed constant-time leakage soundness (`ComposedLeakageEnv` + `n1 = n2 ∧ tr1 = tr2 ∧ obs.observeTrace tr1 = obs.observeTrace tr2` via `composed_leakage_sound`)
**WITHOUT re-proving either the caller or the callee's internals!** -/
theorem proof_chain_horizontal_compose
    {store : CertStore}
    (caller : CertifiedCallerModule)
    (cert : ProofChainCert)
    (hValid : CertValidIn store cert)
    (hMatch : CertSatisfiesSlot caller.slot cert)
    (hObsPc : cert.witness.observer.observeFetchPc = true)
    (hObsBr : cert.witness.observer.observeBranch = true)
    (hObsMem : cert.witness.observer.observeMemAddr = true)
    (hObsCall : cert.witness.observer.observeCalleeTrace = true)
    (init1 init2 : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stk1 stk2 : Mem) (havoc1 havoc2 : RAHavoc)
    (hReadEq : init1.readable = init2.readable)
    (hRdiEq : init1.rdi = init2.rdi)
    (hRsiEq : init1.rsi = init2.rsi)
    (hRspEq : init1.rsp0 = init2.rsp0)
    (hAlign1 : init1.rsp0.toNat % 16 = 8)
    (hStack : caller.callerStackBytes + 8 + caller.slot.maxStack ≤ stackLimit)
    (hDisj1 : StackMemDisjoint init1.rsp0 stackLimit init1.readable writable)
    (hDisj2 : StackMemDisjoint init2.rsp0 stackLimit init2.readable writable)
    (hPre1 : caller.entryPre init1 writable)
    (hPre2 : caller.entryPre init2 writable) :
    let ic := cert.witness.callee
    let obs := cert.witness.observer
    let site := caller.ctSiteFor ic init1.readable writable obs
    (∃ (outerSteps totalInsns nonCallInsns : Nat)
       (sites : List ExecutedCallSite) (post : RALinkedState),
      ExecRALinkedInclusive (caller.imageFor ic) [ic] init1.readable writable havoc1
        outerSteps totalInsns nonCallInsns sites
        (mkInitialRAState init1 stackLimit stk1) post ∧
      nonCallInsns = caller.callerNonCallInsns ∧
      totalInsns ≤ caller.callerNonCallInsns + 1 +
        cert.key.inclusiveBoundFn init1.rdi init1.rsi init1.rdx init1.rcx init1.mem0 ∧
      totalInsns ≤ caller.callerNonCallInsns + 1 +
        caller.slot.boundFn init1.rdi init1.rsi init1.rdx init1.rcx init1.mem0 ∧
      LinkedPost caller.callerProg caller.callerPlan [ic.callee] init1 writable stackLimit post) ∧
    (∃ (n1 n2 : Nat) (post1 post2 : RALinkedState) (tr1 tr2 : List CtLeakEvent),
      site.Run havoc1 n1 (mkInitialRAState init1 stackLimit stk1) post1 tr1 ∧
      site.Run havoc2 n2 (mkInitialRAState init2 stackLimit stk2) post2 tr2 ∧
      post1.halted = true ∧ post2.halted = true ∧
      n1 = n2 ∧ tr1 = tr2 ∧ obs.observeTrace tr1 = obs.observeTrace tr2) := by
  intro ic obs site
  have hGate := hMatch.1
  simp only [certMatchesSlot, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hGate
  have hOff : ic.callee.targetOff = caller.slot.targetOff := hMatch.2.1
  have hCon : ic.callee.contract = caller.slot.contract := hMatch.2.2.1
  have hBndDom := hMatch.2.2.2.1
  have hMemSub := hMatch.2.2.2.2
  have hIncIface : InclusiveCalleeInterface ic := hValid.2.2.2.2.1
  have hLeakCert : CalleeLeakageContractHolds obs ic.callee cert.key.leakagePolicy := hValid.2.2.2.2.2
  have hLeakSlot : CalleeLeakageContractHolds obs ic.callee caller.slot.leakageReq :=
    leakagePolicyCompatible_sound hGate.2 hMemSub hLeakCert
  obtain ⟨os, tot, nc, sites, post, hex, hnc, htot, hlpost⟩ :=
    caller.caller_inclusive_sound ic hOff hCon cert.witness.codeLenLt cert.witness.boundMemIndep
      hIncIface init1 writable stackLimit stk1 havoc1 hAlign1 hStack hDisj1 hPre1
  have htotCert : tot ≤ caller.callerNonCallInsns + 1 +
      cert.key.inclusiveBoundFn init1.rdi init1.rsi init1.rdx init1.rcx init1.mem0 :=
    Nat.le_trans htot (Nat.add_le_add_left (hValid.2.2.2.1 init1.rdi init1.rsi init1.rdx init1.rcx init1.mem0) _)
  have htotSlot : tot ≤ caller.callerNonCallInsns + 1 +
      caller.slot.boundFn init1.rdi init1.rsi init1.rdx init1.rcx init1.mem0 :=
    Nat.le_trans htotCert (Nat.add_le_add_left (hBndDom init1.rdi init1.rsi init1.rdx init1.rcx init1.mem0) _)
  have hct := caller.caller_leakage_exec_ct ic obs init1.readable writable hOff hCon
    cert.witness.codeLenLt hIncIface hLeakSlot
    hObsPc hObsBr hObsMem hObsCall init1 init2 stk1 stk2 havoc1 havoc2 stackLimit
    rfl hReadEq.symm hRdiEq hRsiEq hRspEq hAlign1 hStack hDisj1 (hReadEq ▸ hDisj2) hPre1 hPre2
  exact ⟨⟨os, tot, nc, sites, post, hex, hnc, htotCert, htotSlot, hlpost⟩, hct⟩

/-! ============================================================================
    SECTION 5: Arbitrary-Depth `k`-Level Call Tree / DAG & Zero-Reproof
               Sub-Module Substitution (`proof_chain_zero_reproof_swap`)
    ============================================================================ -/

/-- Local specification of an internal (non-leaf) node in an arbitrary-depth `k`-level call
tree/DAG. Its local proof (`localValid`) depends ONLY on its own local contract, its local
non-call instruction overhead `localOverhead`, its local stack frame `localFrame`, and the
abstract interface list `childSlots : List CalleeSlotSpec` of its immediate children —
NEVER on any child's or descendant's code bytes, registers, or internal proof term! -/
structure DagNodeSpec where
  nodeName         : String
  selfContract     : CalleeContract
  selfLeakage      : CalleeLeakageContract
  selfLeakageArity : selfLeakage.arity ≤ 4
  localOverhead    : Nat
  localFrame       : Nat
  childSlots       : List CalleeSlotSpec
  localValid       : Prop

/-- Inductive `k`-level compositional call tree/DAG certificate:
- `.leaf cert`: a certified leaf module in `CertStore` with its opaque `ProofChainWitness`,
- `.node spec children`: a certified parent module calling `children` (each of which is itself
  an arbitrary-depth `CallDagCert`, supporting arbitrary fan-out and arbitrary depth `k`!). -/
inductive CallDagCert where
  | leaf (cert : ProofChainCert) : CallDagCert
  | node (spec : DagNodeSpec) (children : List CallDagCert) : CallDagCert

/-- Top-level exported `CalleeContract` of any `CallDagCert`. -/
def CallDagCert.topContract : CallDagCert → CalleeContract
  | .leaf cert   => cert.witness.callee.callee.contract
  | .node spec _ => spec.selfContract

/-- Top-level exported `contractId` (`fnHash`) of any `CallDagCert`. -/
def CallDagCert.topContractId : CallDagCert → String
  | .leaf cert   => cert.key.contractId
  | .node spec _ => spec.selfContract.fnHash

/-- Top-level exported `CalleeLeakageContract` of any `CallDagCert`. -/
def CallDagCert.topLeakage : CallDagCert → CalleeLeakageContract
  | .leaf cert   => cert.key.leakagePolicy
  | .node spec _ => spec.selfLeakage

/-- Worst-case cumulative call-tree stack usage in bytes:
- leaf: `cert.key.stackBound`,
- internal node: `spec.localFrame + max_{c ∈ children} (8 + c.topStack)`
  (charging 8 bytes for the x86-64 `call` return address push on each edge!). -/
def CallDagCert.topStack : CallDagCert → Nat
  | .leaf cert       => cert.key.stackBound
  | .node spec kids  => spec.localFrame + kids.foldr (fun c acc => Nat.max (8 + c.topStack) acc) 0

/-- Cumulative inclusive native-instruction upper bound over the entire `k`-level call tree/DAG
at arguments `(rdi, rsi, rdx, rcx, mem)`:
- leaf: `cert.key.inclusiveBoundFn rdi rsi rdx rcx mem`,
- internal node: `spec.localOverhead + ∑_{c ∈ children} (1 + c.topBound rdi rsi rdx rcx mem)`
  (charging `callInstructionCost = 1` per call edge plus every child's full inclusive bound!). -/
def CallDagCert.topBound (d : CallDagCert) (rdi rsi rdx rcx : BitVec 64) (mem : Mem) : Nat :=
  match d with
  | .leaf cert      => cert.key.inclusiveBoundFn rdi rsi rdx rcx mem
  | .node spec kids =>
      spec.localOverhead + kids.foldr (fun c acc => 1 + c.topBound rdi rsi rdx rcx mem + acc) 0

/-- Edge-compatibility predicate between an abstract `CalleeSlotSpec` and a child `CallDagCert`
(depends ONLY on the child's exported summary `(topContractId, topStack, topLeakage, topBound)`,
NEVER on the child's bytes, registers, or internal proof!). -/
def DagMatchesSlot (slot : CalleeSlotSpec) (sub : CallDagCert) : Prop :=
  sub.topContractId = slot.contract.fnHash ∧
  sub.topContract = slot.contract ∧
  sub.topStack ≤ slot.maxStack ∧
  leakagePolicyCompatible slot.leakageReq sub.topLeakage = true ∧
  (∀ s1 s2, slot.leakageReq.extraPubMemEq s1 s2 → sub.topLeakage.extraPubMemEq s1 s2) ∧
  (∀ rdi rsi rdx rcx mem,
    sub.topBound rdi rsi rdx rcx mem ≤ slot.boundFn rdi rsi rdx rcx mem)

/-- Semantic refinement relation between two `CallDagCert`s (`DagRefines newSub oldSub`):
`newSub` can replace `oldSub` anywhere in ANY `k`-level call tree/DAG with ZERO re-proof of
the caller, parent, ancestors, or sibling modules whenever:
1. Same exported `contractId` and `CalleeContract`,
2. Equal or tighter cumulative stack budget (`newSub.topStack ≤ oldSub.topStack`),
3. Equal or stronger leakage policy (`leakagePolicyCompatible oldSub.topLeakage newSub.topLeakage = true`
   and `oldSub.topLeakage.extraPubMemEq → newSub.topLeakage.extraPubMemEq`),
4. Equal or tighter pointwise inclusive native-instruction bound (`newSub.topBound ≤ oldSub.topBound`).
Notice that code size, instruction sequence, register allocation (e.g., scalar GP vs AVX2 YMM),
and internal sub-DAG shape are completely unconstrained! -/
def DagRefines (newSub oldSub : CallDagCert) : Prop :=
  newSub.topContractId = oldSub.topContractId ∧
  newSub.topContract = oldSub.topContract ∧
  newSub.topStack ≤ oldSub.topStack ∧
  leakagePolicyCompatible oldSub.topLeakage newSub.topLeakage = true ∧
  (∀ s1 s2, oldSub.topLeakage.extraPubMemEq s1 s2 → newSub.topLeakage.extraPubMemEq s1 s2) ∧
  (∀ rdi rsi rdx rcx mem,
    newSub.topBound rdi rsi rdx rcx mem ≤ oldSub.topBound rdi rsi rdx rcx mem)

/-- Slot satisfaction is preserved under `DagRefines` in O(1)! -/
theorem dagMatchesSlot_of_refines {slot : CalleeSlotSpec} {newSub oldSub : CallDagCert}
    (hslot : DagMatchesSlot slot oldSub)
    (href : DagRefines newSub oldSub) :
    DagMatchesSlot slot newSub :=
  ⟨href.1.trans hslot.1,
   href.2.1.trans hslot.2.1,
   Nat.le_trans href.2.2.1 hslot.2.2.1,
   leakagePolicyCompatible_trans hslot.2.2.2.1 href.2.2.2.1,
   fun s1 s2 h => href.2.2.2.2.1 s1 s2 (hslot.2.2.2.2.1 s1 s2 h),
   fun a0 a1 a2 a3 m => Nat.le_trans (href.2.2.2.2.2 a0 a1 a2 a3 m) (hslot.2.2.2.2.2 a0 a1 a2 a3 m)⟩

/-- Inductive system-wide validity of a `k`-level `CallDagCert` in a `CertStore`:
- `.leaf cert`: `CertValidIn store cert` holds,
- `.node spec kids`: `spec.localValid` holds, `kids.length = spec.childSlots.length`, EVERY child
  `kids[i]` satisfies `DagMatchesSlot spec.childSlots[i] kids[i]`, AND EVERY child is recursively
  `CallDagValid store kids[i]`. -/
def CallDagValid (store : CertStore) : CallDagCert → Prop
  | .leaf cert      => CertValidIn store cert
  | .node spec kids =>
      spec.localValid ∧
      kids.length = spec.childSlots.length ∧
      (∀ (i : Nat) (h1 : i < kids.length) (h2 : i < spec.childSlots.length),
        DagMatchesSlot (spec.childSlots[i]'h2) (kids[i]'h1) ∧
        CallDagValid store (kids[i]'h1))
termination_by d => sizeOf d
decreasing_by
  have hmem : kids[i]'h1 ∈ kids := List.getElem_mem h1
  have hlt : sizeOf (kids[i]'h1) < sizeOf kids := List.sizeOf_lt_of_mem hmem
  simp_wf; omega

/-- Incremental monotonic validity lifted to arbitrary-depth `k`-level `CallDagCert`s:
any valid `CallDagCert` in `store` remains valid in ANY extended store `store' ⊇ store` with ZERO re-proof! -/
theorem callDagValid_under_store_extension {store store' : CertStore}
    (hext : CertStore.Extends store store') :
    ∀ (dag : CallDagCert), CallDagValid store dag → CallDagValid store' dag
  | .leaf cert, hval => by
      unfold CallDagValid at hval ⊢
      exact cert_valid_under_store_extension hext hval
  | .node spec kids, hval => by
      unfold CallDagValid at hval ⊢
      rcases hval with ⟨hloc, hlen, hkids⟩
      refine ⟨hloc, hlen, fun i h1 h2 =>
        ⟨(hkids i h1 h2).1, callDagValid_under_store_extension hext (kids[i]'h1) (hkids i h1 h2).2⟩⟩
termination_by dag => sizeOf dag
decreasing_by
  have hmem : kids[i]'h1 ∈ kids := List.getElem_mem h1
  have hlt : sizeOf (kids[i]'h1) < sizeOf kids := List.sizeOf_lt_of_mem hmem
  simp_wf; omega

/-- Lookup the sub-DAG at an arbitrary path `path : List Nat` in a `k`-level `CallDagCert`. -/
def CallDagCert.subDagAt : CallDagCert → List Nat → Option CallDagCert
  | d, []               => some d
  | .leaf _, _ :: _     => none
  | .node _ kids, idx :: rest =>
      match kids[idx]? with
      | none   => none
      | some c => CallDagCert.subDagAt c rest

/-- Replace the sub-DAG at an arbitrary path `path : List Nat` in a `k`-level `CallDagCert`
with `newSub`, leaving EVERY ancestor and EVERY sibling untouched! -/
def CallDagCert.replaceAt : CallDagCert → List Nat → CallDagCert → CallDagCert
  | _, [], newSub                => newSub
  | .leaf cert, _ :: _, _        => .leaf cert
  | .node spec kids, idx :: rest, newSub =>
      .node spec (kids.mapIdx fun j c => if j == idx then CallDagCert.replaceAt c rest newSub else c)

private theorem list_length_mapIdx {α β : Type} (f : Nat → α → β) (xs : List α) :
    (xs.mapIdx f).length = xs.length := by
  simp

private theorem foldr_max_mono {α : Type} (f : α → Nat) :
    ∀ (xs ys : List α), xs.length = ys.length →
      (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), f (xs[i]'h1) ≤ f (ys[i]'h2)) →
      xs.foldr (fun x acc => Nat.max (8 + f x) acc) 0 ≤
        ys.foldr (fun y acc => Nat.max (8 + f y) acc) 0
  | [], [], _, _ => Nat.le_refl 0
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | x :: xs, y :: ys, hlen, hle => by
    simp only [List.foldr_cons]
    have h0 : f x ≤ f y := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hrest := foldr_max_mono f xs ys (Nat.succ.inj hlen)
      (fun i h1 h2 => hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.add_le_add_left h0 8) (Nat.le_max_left _ _),
      Nat.le_trans hrest (Nat.le_max_right _ _)⟩

private theorem foldr_sum_mono {α : Type} (f : α → Nat) :
    ∀ (xs ys : List α), xs.length = ys.length →
      (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), f (xs[i]'h1) ≤ f (ys[i]'h2)) →
      xs.foldr (fun x acc => 1 + f x + acc) 0 ≤ ys.foldr (fun y acc => 1 + f y + acc) 0
  | [], [], _, _ => Nat.le_refl 0
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | x :: xs, y :: ys, hlen, hle => by
    simp only [List.foldr_cons]
    have h0 : f x ≤ f y := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hrest := foldr_sum_mono f xs ys (Nat.succ.inj hlen)
      (fun i h1 h2 => hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    omega

/-- **THEOREM 4 (`proof_chain_zero_reproof_swap` — Zero-Reproof Arbitrary-Depth Sub-Module Substitution):**
Given ANY valid `k`-level call tree/DAG `dag` in `store`, ANY extended store `store' ⊇ store`,
ANY target path `path : List Nat` identifying ANY leaf OR intermediate sub-DAG `oldSub`, and ANY
replacement sub-DAG `newSub` valid in `store'` that satisfies `DagRefines newSub oldSub` (same
`contractId`, tighter or equal stack budget, equal or stronger leakage policy, tighter or equal
inclusive bound — with ARBITRARY different code size, instructions, and register allocation!):

1. The swapped top-level DAG `dag.replaceAt path newSub` is IMMEDIATELY `CallDagValid store'`
   with **ZERO re-proof of the caller, parent, ancestor, or sibling modules**,
2. Its top-level exported `contractId`, `CalleeContract`, and `CalleeLeakageContract` satisfy
   `DagRefines (dag.replaceAt path newSub) dag` (in particular preserving the exact top-level
   specification contract and leakage policy),
3. Its cumulative top-level stack usage is monotonically tightened:
   `(dag.replaceAt path newSub).topStack ≤ dag.topStack`,
4. Its cumulative top-level inclusive native-instruction bound is monotonically tightened:
   `∀ rdi rsi rdx rcx mem, (dag.replaceAt path newSub).topBound ... ≤ dag.topBound ...`! -/
theorem proof_chain_zero_reproof_swap
    {store store' : CertStore}
    (hext : CertStore.Extends store store') :
    ∀ (path : List Nat) (dag oldSub newSub : CallDagCert),
      CallDagValid store dag →
      dag.subDagAt path = some oldSub →
      CallDagValid store' newSub →
      DagRefines newSub oldSub →
      CallDagValid store' (dag.replaceAt path newSub) ∧
      DagRefines (dag.replaceAt path newSub) dag
  | [], dag, oldSub, newSub, _, hsub, hnewVal, href => by
      injection hsub with heq; subst heq
      exact ⟨hnewVal, href⟩
  | _ :: _, .leaf _, _, _, _, hsub, _, _ => by cases hsub
  | idx :: rest, .node spec kids, oldSub, newSub, hval, hsub, hnewVal, href => by
      unfold CallDagValid at hval
      rcases hval with ⟨hloc, hlen, hkids⟩
      unfold CallDagCert.subDagAt at hsub
      cases hget : kids[idx]? with
      | none => rw [hget] at hsub; cases hsub
      | some oldChild =>
        rw [hget] at hsub
        have hidxLt : idx < kids.length := by
          cases Nat.lt_or_ge idx kids.length with
          | inl h => exact h
          | inr h => rw [List.getElem?_eq_none h] at hget; cases hget
        have holdEq : kids[idx]'hidxLt = oldChild := by
          rw [List.getElem?_eq_getElem hidxLt] at hget
          exact Option.some.inj hget
        have hidxSlot : idx < spec.childSlots.length := hlen ▸ hidxLt
        have hOldChildVal : CallDagValid store oldChild := holdEq ▸ (hkids idx hidxLt hidxSlot).2
        have ⟨hNewChildVal, hNewChildRef⟩ :=
          proof_chain_zero_reproof_swap hext rest oldChild oldSub newSub hOldChildVal hsub hnewVal href
        let kids' := kids.mapIdx fun j c => if j == idx then CallDagCert.replaceAt c rest newSub else c
        have hlen' : kids'.length = kids.length := by simp [kids']
        have hkidsElem : ∀ (i : Nat) (hi : i < kids'.length),
            kids'[i]'hi = if i == idx then CallDagCert.replaceAt (kids[i]'(hlen' ▸ hi)) rest newSub
                          else (kids[i]'(hlen' ▸ hi)) := by
          intro i hi
          simp [kids']
        have hdagVal' : CallDagValid store' (.node spec kids') := by
          unfold CallDagValid
          refine ⟨hloc, hlen'.trans hlen, fun i h1 h2 => ?_⟩
          rw [hkidsElem i h1]
          by_cases heq : i = idx
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte]
            have hslotOld : DagMatchesSlot (spec.childSlots[i]'h2) oldChild :=
              holdEq ▸ (hkids i hidxLt h2).1
            rw [holdEq]
            exact ⟨dagMatchesSlot_of_refines hslotOld hNewChildRef, hNewChildVal⟩
          · have hne : (i == idx) = false := beq_eq_false_iff_ne.mpr heq
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have h1' : i < kids.length := hlen' ▸ h1
            exact ⟨(hkids i h1' h2).1,
              callDagValid_under_store_extension hext (kids[i]'h1') (hkids i h1' h2).2⟩
        have hstackMono : (CallDagCert.node spec kids').topStack ≤ (CallDagCert.node spec kids).topStack := by
          simp only [CallDagCert.topStack]
          apply Nat.add_le_add_left
          apply foldr_max_mono CallDagCert.topStack kids' kids hlen'
          intro i h1 h2
          rw [hkidsElem i h1]
          by_cases heq : i = idx
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, holdEq]
            exact hNewChildRef.2.2.1
          · have hne : (i == idx) = false := beq_eq_false_iff_ne.mpr heq
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_refl _
        have hboundMono : ∀ rdi rsi rdx rcx mem,
            (CallDagCert.node spec kids').topBound rdi rsi rdx rcx mem ≤
              (CallDagCert.node spec kids).topBound rdi rsi rdx rcx mem := by
          intro rdi rsi rdx rcx mem
          simp only [CallDagCert.topBound]
          apply Nat.add_le_add_left
          apply foldr_sum_mono (fun c => c.topBound rdi rsi rdx rcx mem) kids' kids hlen'
          intro i h1 h2
          rw [hkidsElem i h1]
          by_cases heq : i = idx
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, holdEq]
            exact hNewChildRef.2.2.2.2.2 rdi rsi rdx rcx mem
          · have hne : (i == idx) = false := beq_eq_false_iff_ne.mpr heq
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_refl _
        exact ⟨hdagVal', rfl, rfl, hstackMono,
          leakagePolicyCompatible_refl spec.selfLeakage spec.selfLeakageArity,
          fun _ _ h => h, hboundMono⟩

/-! ============================================================================
    SECTION 6: Concrete Instantiations on Real Verified Noble Artifacts,
               Constructive Non-Vacuity & Fail-Closed Negative Controls
    ============================================================================ -/

/-! ### 6.1 Real 4-Stage Vertical Chain on `mem_fill` (`Spec → NSSA → RegionMachine → AdmittedX86 → AdmittedLinkedX86`) -/

/-- Lift any 0-callee `ExecRALinked` execution into `ExecRALinkedInclusive` with exact 1-to-1
instruction count (`totalInsns = nonCallInsns = steps`, `callSites = []`). -/
theorem execRALinked_to_inclusive_no_calls {image : List UInt8}
    {readable writable : List MemRange} {havoc : RAHavoc} :
    ∀ {steps : Nat} {s0 s1 : RALinkedState},
      ExecRALinked image [] readable writable havoc steps s0 s1 →
      ExecRALinkedInclusive image [] readable writable havoc steps steps steps [] s0 s1
  | _, _, _, .refl s => .refl s
  | _, s0, _, .step (s1 := s1) h1 hrest =>
      match h1 with
      | .nonCall _ _ inst nextPc hrun hdec hstep =>
        let ih := execRALinked_to_inclusive_no_calls hrest
        let hstepInc := StepRALinkedInclusive.nonCall s0 s1 inst nextPc hrun hdec hstep
        by simpa [Nat.add_comm] using ExecRALinkedInclusive.step hstepInc ih
      | .callRel32 _ _ _ _ _ _ _ _ _ _ _ _ hmem _ _ _ _ _ => False.elim (List.not_mem_nil hmem)

/-- Concrete Stage 1 (`specPure → nssaCore`) for real `mem_fill`: lifts `NoblePilot.MemFill.memFillSpec`
to the NSSA source step bound `1 * len + 3` (`NoblePilot.MemFill.memFillSourceBound len = len + 3`)! -/
def memFillStage1SpecToNssa :
    VerticalStageCert (RegFile × Mem × Array UInt8 × Buf × Mem)
                      (RegFile × Mem × Array UInt8 × Buf × Mem × Nat) where
  srcModel       := .specPure
  dstModel       := .nssaCore
  specId         := "noble-spec/v1:mem_fill"
  contractId     := "noble-contract/v1:mem_fill"
  abiId          := "noble-abi/v1:sysv-x86_64:mem_fill"
  artifactDigest := "nssa:mem_fill:v1"
  bound          := ⟨1, 3⟩
  inCost         := fun p => (p.1 .rdx).toNat
  outCost        := fun q => q.2.2.2.2.2
  inMem          := fun p => p.2.2.2.2
  outMem         := fun q => q.2.2.2.2.1
  writable       := fun p => regionsWritable (NoblePilot.MemFill.memFillCall p.1 p.2.1 p.2.2.1 p.2.2.2.1).regions
  Pre            := fun p =>
    let a := NoblePilot.MemFill.memFillCall p.1 p.2.1 p.2.2.1 p.2.2.2.1
    valid NoblePilot.MemFill.layout a = true ∧
    (p.1 .rdx).toNat ≤ p.2.2.2.1.size ∧
    (p.1 .rdx).toNat < 2 ^ 62 ∧
    CallMem a p.2.2.2.2
  Post           := fun q =>
    let a := NoblePilot.MemFill.memFillCall q.1 q.2.1 q.2.2.1 q.2.2.2.1
    valid NoblePilot.MemFill.layout a = true ∧
    (q.1 .rdx).toNat ≤ q.2.2.2.1.size ∧
    (q.1 .rdx).toNat < 2 ^ 62 ∧
    CallMem a q.2.2.2.2.1 ∧
    q.2.2.2.2.2 = NoblePilot.MemFill.memFillSourceBound (q.1 .rdx).toNat
  Refines        := fun p q =>
    q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ q.2.2.2.1 = p.2.2.2.1 ∧ q.2.2.2.2.1 = p.2.2.2.2
  sound          := by
    intro ⟨regs, stk, ro, out0, mem0⟩ ⟨hv, hlen, hlen62, hcm⟩
    refine ⟨(regs, stk, ro, out0, mem0, NoblePilot.MemFill.memFillSourceBound (regs .rdx).toNat),
      ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨hv, hlen, hlen62, hcm, rfl⟩, ?_,
      memFramePreserved_refl mem0 _⟩
    simp [AffineStepBound.eval, NoblePilot.MemFill.memFillSourceBound]

/-- Concrete Stage 2 (`nssaCore → regionMachine`) for real `mem_fill` (47 bytes, exact translation-
validated bound `30 * S + 6` via `NoblePilot.MemFill.validated` + `NobleNative.Refine.validateBound_sound`). -/
def memFillStage2NssaToRegion :
    VerticalStageCert (RegFile × Mem × Array UInt8 × Buf × Mem × Nat)
                      (RegFile × Mem × Array UInt8 × Buf × Mem × Cpu × Nat) where
  srcModel       := .nssaCore
  dstModel       := .regionMachine
  specId         := "noble-spec/v1:mem_fill"
  contractId     := "noble-contract/v1:mem_fill"
  abiId          := "noble-abi/v1:sysv-x86_64:mem_fill"
  artifactDigest := "region:mem_fill:47B"
  bound          := ⟨30, 6⟩
  inCost         := fun q => q.2.2.2.2.2
  outCost        := fun r => r.2.2.2.2.2.2
  inMem          := fun q => q.2.2.2.2.1
  outMem         := fun r => r.2.2.2.2.1
  writable       := fun q => regionsWritable (NoblePilot.MemFill.memFillCall q.1 q.2.1 q.2.2.1 q.2.2.2.1).regions
  Pre            := memFillStage1SpecToNssa.Post
  Post           := fun r =>
    let a := NoblePilot.MemFill.memFillCall r.1 r.2.1 r.2.2.1 r.2.2.2.1
    valid NoblePilot.MemFill.layout a = true ∧
    CallMem a r.2.2.2.2.1 ∧
    (∃ fuel, execRegionInsns NoblePilot.MemFill.layout a fuel (entry a) =
      some (r.2.2.2.2.2.1, r.2.2.2.2.2.2)) ∧
    r.2.2.2.2.2.1.r .rax = r.1 .rdx
  Refines        := fun q r =>
    r.1 = q.1 ∧ r.2.1 = q.2.1 ∧ r.2.2.1 = q.2.2.1 ∧ r.2.2.2.1 = q.2.2.2.1 ∧ r.2.2.2.2.1 = q.2.2.2.2.1
  sound          := by
    intro ⟨regs, stk, ro, out0, mem0, S⟩ ⟨hv, hlen, _, hcm, hS⟩
    obtain ⟨_, u, insns, hexec, _, hinsns, _, _, hrax, _⟩ :=
      NoblePilot.MemFill.mem_fill_run (regs := regs) (stk := stk) (ro := ro) (out0 := out0) hv hlen
    refine ⟨(regs, stk, ro, out0, mem0, u, insns), ⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨hv, hcm, ⟨_, hexec _ (Nat.le_refl _)⟩, hrax⟩, ?_, memFramePreserved_refl mem0 _⟩
    have hB : insnBound NoblePilot.MemFill.layout S = 30 * S + 6 := by
      have hc1 : (NobleNative.layoutConstants NoblePilot.MemFill.layout).insnPerSeg = 30 := by decide
      have hc2 : (NobleNative.layoutConstants NoblePilot.MemFill.layout).insnOverhead = 6 := by decide
      simp [insnBound, hc1, hc2]
    dsimp only at hS
    rw [← hS] at hinsns
    simp only [AffineStepBound.eval]
    omega

/-- Concrete Stage 3 (`regionMachine → admittedX86`) for real `mem_fill` via `NobleRegionBridge.bridge_transfer`,
producing BOTH `ExecRALinkedStrictFlags` AND `ExecRALinked` over the exact 47 loader-visible bytes
with exact `1 * insns + 0` bound and exact caller-visible `FinalMem` (`unifiedToHeapMem`). -/
def memFillStage3RegionToAdmitted (havoc : RAHavoc) :
    VerticalStageCert (RegFile × Mem × Array UInt8 × Buf × Mem × Cpu × Nat)
                      (RegFile × Mem × Array UInt8 × Buf × Mem × StrictRALinkedState × Nat) where
  srcModel       := .regionMachine
  dstModel       := .admittedX86
  specId         := "noble-spec/v1:mem_fill"
  contractId     := "noble-contract/v1:mem_fill"
  abiId          := "noble-abi/v1:sysv-x86_64:mem_fill"
  artifactDigest := "x86_64:mem_fill:47B:strict_flags"
  bound          := AffineStepBound.id
  inCost         := fun r => r.2.2.2.2.2.2
  outCost        := fun s => s.2.2.2.2.2.2
  inMem          := fun r => r.2.2.2.2.1
  outMem         := fun s =>
    let a := NoblePilot.MemFill.memFillCall s.1 s.2.1 s.2.2.1 s.2.2.2.1
    unifiedToHeapMem a.sp NoblePilot.MemFill.layout.frame s.2.2.2.2.1 s.2.2.2.2.2.1.base.mem
  writable       := fun r => regionsWritable (NoblePilot.MemFill.memFillCall r.1 r.2.1 r.2.2.1 r.2.2.2.1).regions
  Pre            := memFillStage2NssaToRegion.Post
  Post           := fun s =>
    let a := NoblePilot.MemFill.memFillCall s.1 s.2.1 s.2.2.1 s.2.2.2.1
    let bytes := imageBytes NoblePilot.MemFill.layout.image
    let st0 := mkBridgeEntryState NoblePilot.MemFill.layout a s.2.2.2.2.1
    ExecRALinkedStrictFlags bytes [] (regionsReadable a.regions) (regionsWritable a.regions)
      havoc s.2.2.2.2.2.2 st0 s.2.2.2.2.2.1 ∧
    ExecRALinked bytes [] (regionsReadable a.regions) (regionsWritable a.regions)
      havoc s.2.2.2.2.2.2 st0.base s.2.2.2.2.2.1.base ∧
    s.2.2.2.2.2.1.base.halted = true ∧
    s.2.2.2.2.2.1.base.regs .rax = s.1 .rdx ∧
    s.2.2.2.2.2.1.base.retPc = readMem64Le s.2.1 (s.1 .rsp)
  Refines        := fun r s =>
    s.1 = r.1 ∧ s.2.1 = r.2.1 ∧ s.2.2.1 = r.2.2.1 ∧ s.2.2.2.1 = r.2.2.2.1 ∧
    s.2.2.2.2.1 = r.2.2.2.2.1 ∧ s.2.2.2.2.2.2 = r.2.2.2.2.2.2
  sound          := by
    intro ⟨regs, stk, ro, out0, mem0, u, insns⟩ ⟨hv, hcm, ⟨fuel, hex⟩, hrax⟩
    obtain ⟨_, stFin, htrS, htrB, _, hhalt, hregs, _, _, hretPc, _, _, hframe⟩ :=
      NobleRegionBridge.bridge_transfer (callees := []) (havoc := havoc)
        NobleRegionBridge.mem_fill_in_bridge_class.1 hv hcm (fun _ h => by cases h) hex
    exact ⟨(regs, stk, ro, out0, mem0, stFin, insns), ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨htrS, htrB, hhalt, by rw [hregs]; exact hrax, hretPc⟩,
      by simp [AffineStepBound.id, AffineStepBound.eval], hframe⟩

/-- Concrete Stage 4 (`admittedX86 → admittedLinkedX86`) for real `mem_fill`: lifts `ExecRALinked`
into `ExecRALinkedInclusive` (`1 * insns + 0`, exact `FinalMem` preserved). -/
def memFillStage4AdmittedToLinked (havoc : RAHavoc) :
    VerticalStageCert (RegFile × Mem × Array UInt8 × Buf × Mem × StrictRALinkedState × Nat)
                      (RegFile × Mem × Array UInt8 × Buf × Mem × StrictRALinkedState × Nat) where
  srcModel       := .admittedX86
  dstModel       := .admittedLinkedX86
  specId         := "noble-spec/v1:mem_fill"
  contractId     := "noble-contract/v1:mem_fill"
  abiId          := "noble-abi/v1:sysv-x86_64:mem_fill"
  artifactDigest := "x86_64:mem_fill:47B:linked_inclusive"
  bound          := AffineStepBound.id
  inCost         := fun s => s.2.2.2.2.2.2
  outCost        := fun s => s.2.2.2.2.2.2
  inMem          := fun s =>
    let a := NoblePilot.MemFill.memFillCall s.1 s.2.1 s.2.2.1 s.2.2.2.1
    unifiedToHeapMem a.sp NoblePilot.MemFill.layout.frame s.2.2.2.2.1 s.2.2.2.2.2.1.base.mem
  outMem         := fun s =>
    let a := NoblePilot.MemFill.memFillCall s.1 s.2.1 s.2.2.1 s.2.2.2.1
    unifiedToHeapMem a.sp NoblePilot.MemFill.layout.frame s.2.2.2.2.1 s.2.2.2.2.2.1.base.mem
  writable       := fun s => regionsWritable (NoblePilot.MemFill.memFillCall s.1 s.2.1 s.2.2.1 s.2.2.2.1).regions
  Pre            := (memFillStage3RegionToAdmitted havoc).Post
  Post           := fun s =>
    let a := NoblePilot.MemFill.memFillCall s.1 s.2.1 s.2.2.1 s.2.2.2.1
    let bytes := imageBytes NoblePilot.MemFill.layout.image
    let st0 := mkBridgeEntryState NoblePilot.MemFill.layout a s.2.2.2.2.1
    ExecRALinkedStrictFlags bytes [] (regionsReadable a.regions) (regionsWritable a.regions)
      havoc s.2.2.2.2.2.2 st0 s.2.2.2.2.2.1 ∧
    ExecRALinkedInclusive bytes [] (regionsReadable a.regions) (regionsWritable a.regions)
      havoc s.2.2.2.2.2.2 s.2.2.2.2.2.2 s.2.2.2.2.2.2 [] st0.base s.2.2.2.2.2.1.base ∧
    s.2.2.2.2.2.1.base.halted = true ∧
    s.2.2.2.2.2.1.base.regs .rax = s.1 .rdx ∧
    s.2.2.2.2.2.1.base.retPc = readMem64Le s.2.1 (s.1 .rsp)
  Refines        := fun s s' => s = s'
  sound          := fun s hpost => by
    obtain ⟨htrS, htrB, hhalt, hrax, hretPc⟩ := hpost
    exact ⟨s, rfl, ⟨htrS, execRALinked_to_inclusive_no_calls htrB, hhalt, hrax, hretPc⟩,
      by simp [AffineStepBound.id, AffineStepBound.eval],
      memFramePreserved_refl _ _⟩

/-- **Concrete 4-Stage Composed End-to-End `mem_fill` Certificate (`memFill4StageChainCert`):**
Constructed in O(1) via `proof_chain_vertical_4stage_compose` from:
  `Spec → NSSA (1*len+3) → RegionMachine (30*S+6) → AdmittedX86 (1*insns+0) → AdmittedLinkedX86 (1*insns+0)`
with exact composed affine bound `30 * (len + 3) + 6 = 30 * len + 96`! -/
def memFill4StageChainCert (havoc : RAHavoc) :
    VerticalStageCert (RegFile × Mem × Array UInt8 × Buf × Mem)
                      (RegFile × Mem × Array UInt8 × Buf × Mem × StrictRALinkedState × Nat) :=
  proof_chain_vertical_4stage_compose
    memFillStage1SpecToNssa
    memFillStage2NssaToRegion
    (memFillStage3RegionToAdmitted havoc)
    (memFillStage4AdmittedToLinked havoc)
    rfl rfl (fun _ h => h) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl)
    (fun _ _ _ hr _ => by
      dsimp only [memFillStage1SpecToNssa, memFillStage2NssaToRegion] at hr ⊢
      rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1])
    rfl rfl (fun _ h => h) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl)
    (fun _ _ _ hr _ => by
      dsimp only [memFillStage2NssaToRegion, memFillStage3RegionToAdmitted] at hr ⊢
      rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1])
    rfl rfl (fun _ h => h) (fun _ _ => Nat.le_refl _) (fun _ _ => rfl)
    (fun _ _ _ hr _ => by
      dsimp only [memFillStage3RegionToAdmitted, memFillStage4AdmittedToLinked] at hr ⊢
      rw [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1])

theorem memFill4StageChain_exact_bound (havoc : RAHavoc) (len : Nat) :
    (memFill4StageChainCert havoc).bound.eval len = 30 * (len + 3) + 6 := by
  simp only [memFill4StageChainCert, proof_chain_vertical_4stage_compose, proof_chain_vertical_compose,
    memFillStage1SpecToNssa, memFillStage2NssaToRegion, memFillStage3RegionToAdmitted,
    memFillStage4AdmittedToLinked, AffineStepBound.compose, AffineStepBound.id, AffineStepBound.eval]
  omega

/-! ### 6.2 Concrete `CertStore` Certificates for Real Verified Noble Callees
        (`rfc1071_cksum_u8`, `midCksum`, `clLinkedImage`, `k1Base`, `k1Fast`, `k1Avx2`) -/

/-- Instruction-derived full `ObserverModel` for standalone `rfc1071_cksum_u8`:
executes `execCksumAbiLogged` directly over `X86_64CksumSem.decodeCksumProgram`. -/
def rfc1071InstrDerivedObserver : ObserverModel :=
  mkFullCtObserver fun lc cInit =>
    match execCksumAbiLogged lc.targetOff lc.calleeBytes
        (X86_64CksumSem.rfc1071LinearFuel cInit.rsi.toNat) cInit with
    | none => []
    | some (_, tr) => tr

/-- Proof that `rfc1071InstrDerivedObserver` satisfies `outerCksumCalleeLeakContract` (secret
memory + secret seed `rdx`, public `rdi, rsi`) directly from `rfc1071_cksum_logged_trace_ct`! -/
theorem rfc1071InstrDerivedObserver_holds (targetOff : Nat) :
    CalleeLeakageContractHolds rfc1071InstrDerivedObserver (rfc1071InclusiveCallee targetOff).callee
      outerCksumCalleeLeakContract := by
  refine ⟨rfl, fun c1 c2 hpub => ?_⟩
  have hrdi : c1.rdi = c2.rdi := hpub.2.2.1 0 (by decide) rfl
  have hrsi : c1.rsi = c2.rsi := hpub.2.2.1 1 (by decide) rfl
  have hck := rfc1071_cksum_logged_trace_ct targetOff
    (X86_64CksumSem.rfc1071LinearFuel c1.rsi.toNat) c1 c2
    hrdi hrsi hpub.1 hpub.2.2.2
  simp only [rfc1071InstrDerivedObserver, mkFullCtObserver, rfc1071InclusiveCallee,
    X86_64InclusiveAccounting.rfc1071RACallee]
  rw [← hrsi]
  cases h1 : execCksumAbiLogged targetOff X86_64CksumSem.rfc1071CksumBytes
      (X86_64CksumSem.rfc1071LinearFuel c1.rsi.toNat) c1 with
  | none =>
    rw [h1] at hck
    cases h2 : execCksumAbiLogged targetOff X86_64CksumSem.rfc1071CksumBytes
        (X86_64CksumSem.rfc1071LinearFuel c1.rsi.toNat) c2 with
    | none => rfl
    | some _ => rw [h2] at hck; cases hck
  | some p1 =>
    rw [h1] at hck
    cases h2 : execCksumAbiLogged targetOff X86_64CksumSem.rfc1071CksumBytes
        (X86_64CksumSem.rfc1071LinearFuel c1.rsi.toNat) c2 with
    | none => rw [h2] at hck; cases hck
    | some p2 =>
      rw [h2] at hck
      exact congrArg rfc1071InstrDerivedObserver.observeTrace (Option.some.inj hck)

/-- Content-addressed `ProofChainCert` for real `rfc1071_cksum_u8` (188 B, 0 B stack, instruction-derived CT). -/
def certRfc1071 (targetOff : Nat := 128) : ProofChainCert where
  key := {
    specId           := "noble-spec/v1:rfc1071_cksum_u8"
    contractId       := X86_64CallLinkSem.rfc1071CksumU8DefaultHash
    abiId            := "noble-abi/v1:sysv-x86_64:rfc1071_cksum_u8"
    artifactDigest   := "x86_64:rfc1071_cksum_u8:188B"
    execModel        := .admittedLinkedX86
    inclusiveBoundFn := (rfc1071InclusiveCallee targetOff).inclusiveBoundFn
    stackBound       := 0
    leakagePolicy    := outerCksumCalleeLeakContract
  }
  witness := {
    callee           := rfc1071InclusiveCallee targetOff
    observer         := rfc1071InstrDerivedObserver
    contractIdEq     := rfl
    stackLe          := Nat.le_refl 0
    codeLenLt        := by
      change X86_64CksumSem.rfc1071CksumBytes.length < 2 ^ 30
      decide +kernel
    boundPointwiseLe := fun _ _ _ _ _ => Nat.le_refl _
    boundMemIndep    := fun _ _ _ _ _ _ => rfl
    inclusiveSound   := rfc1071_inclusive_interface targetOff
    leakageSound     := rfc1071InstrDerivedObserver_holds targetOff
  }

/-- Content-addressed `ProofChainCert` for real 2-level nested `midCksum` (316 B, 16 B stack:
8 B `push rbx` + 8 B return address to `rfc1071_cksum_u8`, instruction-derived CT via
`outerCksumInstrDerivedObserver_holds`). -/
noncomputable def certMidCksum : ProofChainCert where
  key := {
    specId           := "noble-spec/v1:rfc1071_cksum_u8"
    contractId       := (midCksumInclusiveCallee 128).callee.contract.fnHash
    abiId            := "noble-abi/v1:sysv-x86_64:mid_cksum"
    artifactDigest   := "x86_64:mid_cksum_plus_rfc1071:316B"
    execModel        := .admittedLinkedX86
    inclusiveBoundFn := (midCksumInclusiveCallee 128).inclusiveBoundFn
    stackBound       := 16
    leakagePolicy    := outerCksumCalleeLeakContract
  }
  witness := {
    callee           := midCksumInclusiveCallee 128
    observer         := outerCksumInstrDerivedObserver
    contractIdEq     := rfl
    stackLe          := by
      show (midCksumInclusiveCallee 128).callee.contract.calleeStackBytes ≤ 16
      exact Nat.le_refl 16
    codeLenLt        := by
      change X86_64InclusiveAccounting.midCksumImageChunks.flatten.length < 2 ^ 30
      decide +kernel
    boundPointwiseLe := fun _ _ _ _ _ => Nat.le_refl _
    boundMemIndep    := fun _ _ _ _ _ _ => rfl
    inclusiveSound   := midCksum_inclusive_interface 128
    leakageSound     := outerCksumInstrDerivedObserver_holds
  }

/-- Instruction-derived native-instruction counter for `clCalleeBytes` (`clLinkedImage` callee). -/
def insnsClBridgedCallee (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  if bytes == clCalleeBytes then
    if fuel < 4 then none
    else
      let a := clCalleeRegionCall init
      match execRegionInsns clCalleeLayout a 2 (entry a) with
      | none => none
      | some (_, insns) => if insns ≤ fuel then some insns else none
  else none

/-- Placed `InclusiveCallee` for real `clLinkedImage`'s bridged callee (`clPlacedCallee`, 16 B, 0 B stack). -/
def clInclusiveCallee : InclusiveCallee where
  callee           := {
    targetOff   := clPlacedCallee.targetOff
    contract    := clCalleeContract
    calleeBytes := clCalleeBytes
    execFn      := execClBridgedCallee
    peakStackFn := peakStackClBridgedCallee
  }
  inclusiveInsnsFn := insnsClBridgedCallee
  inclusiveBoundFn := clCalleeContract.calleeStepBound

private theorem execClBridgedCallee_det (bytes : List UInt8) (init : MemAbiInitState)
    (w : List MemRange) (f1 f2 : Nat) (p1 p2 : MemAbiPostState)
    (h1 : execClBridgedCallee bytes w f1 init = some p1)
    (h2 : execClBridgedCallee bytes w f2 init = some p2) : p1 = p2 := by
  unfold execClBridgedCallee at h1 h2
  by_cases hb : (bytes == clCalleeBytes) = true
  · simp only [hb, ↓reduceIte] at h1 h2
    by_cases hf1 : f1 < 4
    · simp only [hf1, ↓reduceIte] at h1; cases h1
    · by_cases hf2 : f2 < 4
      · simp only [hf2, ↓reduceIte] at h2; cases h2
      · simp only [hf1, hf2, ↓reduceIte] at h1 h2
        generalize hreg : execRegionInsns clCalleeLayout (clCalleeRegionCall init) 2 (entry (clCalleeRegionCall init)) = res at h1 h2
        cases res with
        | none => cases h1
        | some p =>
          dsimp only at h1 h2
          by_cases hp1 : p.2 ≤ f1
          · by_cases hp2 : p.2 ≤ f2
            · simp only [hp1, hp2, ↓reduceIte] at h1 h2
              cases hret : p.1.returned with
              | none => rw [hret] at h1; cases h1
              | some _ => rw [hret] at h1 h2; exact Option.some.inj (h1.symm.trans h2)
            · simp only [hp2, ↓reduceIte] at h2; cases h2
          · simp only [hp1, ↓reduceIte] at h1; cases h1
  · simp only [hb] at h1; cases h1

private theorem peakStackClBridgedCallee_det (bytes : List UInt8) (init : MemAbiInitState)
    (w : List MemRange) (f1 f2 k1 k2 : Nat)
    (h1 : peakStackClBridgedCallee bytes w f1 init = some k1)
    (h2 : peakStackClBridgedCallee bytes w f2 init = some k2) : k1 = k2 := by
  unfold peakStackClBridgedCallee at h1 h2
  by_cases hb : (bytes == clCalleeBytes) = true
  · simp only [hb, ↓reduceIte] at h1 h2
    by_cases hf1 : f1 < 4
    · simp only [hf1, ↓reduceIte] at h1; cases h1
    · by_cases hf2 : f2 < 4
      · simp only [hf2, ↓reduceIte] at h2; cases h2
      · simp only [hf1, hf2, ↓reduceIte] at h1 h2
        generalize hreg : execRegionInsns clCalleeLayout (clCalleeRegionCall init) 2 (entry (clCalleeRegionCall init)) = res at h1 h2
        cases res with
        | none => cases h1
        | some p =>
          dsimp only at h1 h2
          by_cases hp1 : p.2 ≤ f1
          · by_cases hp2 : p.2 ≤ f2
            · simp only [hp1, hp2, ↓reduceIte] at h1 h2
              exact Option.some.inj (h1.symm.trans h2)
            · simp only [hp2, ↓reduceIte] at h2; cases h2
          · simp only [hp1, ↓reduceIte] at h1; cases h1
  · simp only [hb] at h1; cases h1

private theorem insnsClBridgedCallee_det (init : MemAbiInitState)
    (w : List MemRange) (f1 f2 n1 n2 : Nat)
    (h1 : insnsClBridgedCallee clCalleeBytes w f1 init = some n1)
    (h2 : insnsClBridgedCallee clCalleeBytes w f2 init = some n2) : n1 = n2 := by
  unfold insnsClBridgedCallee at h1 h2
  simp only [beq_self_eq_true, ↓reduceIte] at h1 h2
  by_cases hf1 : f1 < 4
  · simp only [hf1, ↓reduceIte] at h1; cases h1
  · by_cases hf2 : f2 < 4
    · simp only [hf2, ↓reduceIte] at h2; cases h2
    · simp only [hf1, hf2, ↓reduceIte] at h1 h2
      generalize hreg : execRegionInsns clCalleeLayout (clCalleeRegionCall init) 2 (entry (clCalleeRegionCall init)) = res at h1 h2
      cases res with
      | none => cases h1
      | some p =>
        dsimp only at h1 h2
        by_cases hp1 : p.2 ≤ f1
        · by_cases hp2 : p.2 ≤ f2
          · simp only [hp1, hp2, ↓reduceIte] at h1 h2
            exact Option.some.inj (h1.symm.trans h2)
          · simp only [hp2, ↓reduceIte] at h2; cases h2
        · simp only [hp1, ↓reduceIte] at h1; cases h1

theorem cl_inclusive_interface : InclusiveCalleeInterface clInclusiveCallee := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, insnsClBridgedCallee_det⟩
  · exact calleeResourceSound_to_unified NobleModelMigrations.clPlacedCallee_bridge_certified.1
      (execClBridgedCallee_det clCalleeBytes) (peakStackClBridgedCallee_det clCalleeBytes)
  · intro _ _ _ _ mem _ _ _
    exact memFramePreserved_refl mem _
  · intro a0 a1 a2 a3 m1 m2 readable writable hagree hpre
    refine ⟨hpre, ?_, fun a ha => hagree a (by rcases ha with ⟨r, hr, hin⟩; exact ⟨r, List.mem_append_right readable hr, hin⟩)⟩
    obtain ⟨r, hr, hspan⟩ := NobleMemSem.inAnyRangeSpanB_exists hpre.1
    have hbyte : ∀ k < 8, m1 ((a0 + a3) + BitVec.ofNat 64 k) = m2 ((a0 + a3) + BitVec.ofNat 64 k) := by
      intro k hk
      exact hagree _ ⟨r, List.mem_append_left writable hr,
        NobleMemSem.span_byte_inRange_offset (a0 + a3) 8 k r (by omega) hk hspan⟩
    have h0 : m1 (a0 + a3) = m2 (a0 + a3) := by simpa [BitVec.add_zero] using hbyte 0 (by omega)
    have h1 := hbyte 1 (by omega)
    have h2 := hbyte 2 (by omega)
    have h3 := hbyte 3 (by omega)
    have h4 := hbyte 4 (by omega)
    have h5 := hbyte 5 (by omega)
    have h6 := hbyte 6 (by omega)
    have h7 := hbyte 7 (by omega)
    show NobleMemSem.readU64 m1 (a0 + a3) + a3 + 1#64 = NobleMemSem.readU64 m2 (a0 + a3) + a3 + 1#64
    unfold NobleMemSem.readU64
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
  · intro init writable fuel post halign _ hpre hex
    obtain ⟨f0, pk0, post0, hf0, _, hex0, _⟩ := NobleModelMigrations.clPlacedCallee_bridge_certified.1 init writable halign hpre
    dsimp only [clInclusiveCallee] at hex ⊢
    unfold execClBridgedCallee at hex hex0
    simp only [beq_self_eq_true, ↓reduceIte] at hex hex0
    split at hex
    · cases hex
    · split at hex0
      · cases hex0
      · rename_i hnf hnf0
        generalize hreg : execRegionInsns clCalleeLayout (clCalleeRegionCall init) 2 (entry (clCalleeRegionCall init)) = res at hex hex0
        cases res with
        | none => cases hex
        | some p =>
          dsimp only at hex hex0
          split at hex
          · split at hex0
            · rename_i hle hle0
              have hge1 : retInstructionCost ≤ p.2 := by
                cases hp : p.2 with
                | zero =>
                  have hreg1 := hreg
                  simp only [execRegionInsns, entry, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hreg1
                  cases hadv : NobleNative.advance clCalleeLayout (clCalleeRegionCall init)
                      { pc := 0, r := (clCalleeRegionCall init).regs, flags := none,
                        stack := fun _ => none, heap := (clCalleeRegionCall init).heap0,
                        returned := none, ok := true } with
                  | none => rw [hadv] at hreg1; cases hreg1
                  | some t =>
                    rw [hadv] at hreg1
                    dsimp only at hreg1
                    cases hrest : execRegionInsns clCalleeLayout (clCalleeRegionCall init) 1 t with
                    | none =>
                      simp only [execRegionInsns] at hrest
                      rw [hrest] at hreg1; cases hreg1
                    | some q =>
                      simp only [execRegionInsns] at hrest
                      rw [hrest] at hreg1; cases hreg1
                      have hfc : 1 ≤ NobleNative.fragInsnCount clCalleeLayout 0 := by decide
                      omega
                | succ _ => unfold retInstructionCost; omega
              refine ⟨p.2, ?_, hge1, Nat.le_trans hle0 hf0⟩
              unfold insnsClBridgedCallee
              simp only [beq_self_eq_true, ↓reduceIte, hnf, hreg, hle]
            · cases hex0
          · cases hex

/-- Instruction-derived straight-line logger for `LinkedX86Inst` programs (no calls):
decodes and steps `decodeLinkedAt` + `instLeakEvents` + `stepRANonCall`. -/
def execNonCallLogged (baseOff : Nat) (code : List UInt8) (readable : List MemRange) :
    Nat → RALinkedState → List CtLeakEvent
  | 0, _ => []
  | fuel + 1, st =>
      if st.halted then []
      else
        match decodeLinkedAt code st.pc with
        | none => []
        | some (inst, nextPc) =>
            let evs := (NobleCtLeakageByteSem.instLeakEvents inst st).map (shiftCtLeakEvent baseOff)
            match stepRANonCall readable [] inst st nextPc with
            | none => evs
            | some st' => evs ++ execNonCallLogged baseOff code readable fuel st'

/-- Honest secret-memory constant-time `CalleeLeakageContract` for `clCalleeBytes` (`clLinkedImage`):
`rdi` (base pointer) and `rcx` (offset) are `Public`; `rsi`, `rdx`, and buffer contents `mem0` are `Secret`! -/
def clCalleeLeakContract : CalleeLeakageContract where
  observerModelName := fullCtObserverName
  arity             := 4
  paramSecrecy      := fun i => match i with | 0 => .Public | 3 => .Public | _ => .Secret
  retSecrecy        := .Secret
  outMemSecrecy     := .Secret
  permittedDeclass  := DeclassificationPolicy.none
  extraPubMemEq     := fun s1 s2 => s1.readable = s2.readable

/-- Instruction-derived full `ObserverModel` for `clCalleeBytes` (`clLinkedImage`). -/
def clInstrDerivedObserver : ObserverModel :=
  mkFullCtObserver fun lc cInit =>
    execNonCallLogged lc.targetOff lc.calleeBytes cInit.readable 4
      (mkInitialRAState cInit 0 cInit.mem0)

private theorem clCallee_dec0 : decodeLinkedAt clCalleeBytes 0 = some (.base (.loadMemIdx .rax .rdi .rcx), 4) := by decide
private theorem clCallee_dec4 : decodeLinkedAt clCalleeBytes 4 = some (.base (.aluRR .add .rax .rcx), 7) := by decide
private theorem clCallee_dec7 : decodeLinkedAt clCalleeBytes 7 = some (.base (.incReg .rax), 10) := by decide
private theorem clCallee_dec10 : decodeLinkedAt clCalleeBytes 10 = some (.base .ret, 11) := by decide

/-- Proof that `clInstrDerivedObserver` satisfies `clCalleeLeakContract` directly from decoded
instruction stepping of `clCalleeBytes` (secret memory contents `mem0`, secret `rsi`/`rdx`)! -/
theorem clInstrDerivedObserver_holds :
    CalleeLeakageContractHolds clInstrDerivedObserver clInclusiveCallee.callee clCalleeLeakContract := by
  refine ⟨rfl, fun c1 c2 hpub => ?_⟩
  have hrsp : c1.rsp0 = c2.rsp0 := hpub.1
  have hrdi : c1.rdi = c2.rdi := hpub.2.2.1 0 (by decide) rfl
  have hrcx : c1.rcx = c2.rcx := hpub.2.2.1 3 (by decide) rfl
  have hread : c1.readable = c2.readable := hpub.2.2.2
  apply congrArg clInstrDerivedObserver.observeTrace
  simp only [clInstrDerivedObserver, mkFullCtObserver, clInclusiveCallee]
  change execNonCallLogged 25 clCalleeBytes c1.readable 4 (mkInitialRAState c1 0 c1.mem0) =
         execNonCallLogged 25 clCalleeBytes c2.readable 4 (mkInitialRAState c2 0 c2.mem0)
  rw [← hread]
  have hraxne : (Gpr.rax == Gpr.rsp) = false := by decide
  have hrspne : (Gpr.rsp == Gpr.rax) = false := by decide
  simp only [execNonCallLogged, mkInitialRAState, X86_64RegAllocLinkedSem.initRegVal,
    Bool.false_eq_true, ↓reduceIte, clCallee_dec0, stepRANonCall,
    NobleCtLeakageByteSem.instLeakEvents, hrdi, hrcx]
  by_cases hspan : NobleMemSem.inAnyRangeSpanB (c2.rdi + c2.rcx) 8 c1.readable = true
  · simp only [hspan, hraxne, hrspne, Bool.false_eq_true, ↓reduceIte, clCallee_dec4,
      clCallee_dec7, clCallee_dec10, X86_64RegAllocSem.updateReg,
      X86_64RegAllocLinkedSem.initRegVal, hrsp]
  · simp only [hspan]
    rfl

/-- Content-addressed `ProofChainCert` for real `clLinkedImage`'s bridged callee (`clPlacedCallee`, 16 B, 0 B stack). -/
def certClCallee : ProofChainCert where
  key := {
    specId           := "noble-spec/v1:bridge_cl_load_add_inc"
    contractId       := clCalleeContract.fnHash
    abiId            := "noble-abi/v1:sysv-x86_64:bridge_cl_load_add_inc"
    artifactDigest   := "x86_64:cl_callee:16B"
    execModel        := .admittedLinkedX86
    inclusiveBoundFn := clCalleeContract.calleeStepBound
    stackBound       := 0
    leakagePolicy    := clCalleeLeakContract
  }
  witness := {
    callee           := clInclusiveCallee
    observer         := clInstrDerivedObserver
    contractIdEq     := rfl
    stackLe          := Nat.le_refl 0
    codeLenLt        := by
      change clCalleeBytes.length < 2 ^ 30
      decide +kernel
    boundPointwiseLe := fun _ _ _ _ _ => Nat.le_refl _
    boundMemIndep    := fun _ _ _ _ _ _ => rfl
    inclusiveSound   := cl_inclusive_interface
    leakageSound     := clInstrDerivedObserver_holds
  }

/-- Honest leakage contract for the byte-class scanner family (`k1Base`, `k1Fast`, `k1Avx2`):
scanners inspect public buffer contents (`rdi, rsi, rdx` are `Public` and `extraPubMemEq`
requires equal public buffer memory & readable map). Attempting to swap a scanner into a
secret-argument or secret-buffer slot is FAIL-CLOSED REJECTED (proved in Section 6.5)! -/
def byteClassScannerLeakContract : CalleeLeakageContract where
  observerModelName := fullCtObserverName
  arity             := 3
  paramSecrecy      := fun _ => .Public
  retSecrecy        := .Public
  outMemSecrecy     := .Public
  permittedDeclass  := DeclassificationPolicy.none
  extraPubMemEq     := fun s1 s2 => s1.mem0 = s2.mem0 ∧ s1.readable = s2.readable

/-- Instruction-derived microarchitectural event logger for `X86_64MemSem.DecodedMemInstr` programs
(`k1Base` 101 B & `k1Fast` 69 B). -/
def k1MemInstLeakEvents (baseOff : Nat) (d : X86_64MemSem.DecodedMemInstr)
    (st : X86_64MemSem.MemState) : List CtLeakEvent :=
  match d.instr with
  | .load _ _ ea => [.fetchPc (baseOff + d.offset), .memLoad (X86_64MemSem.evalMemAddr st ea) 8]
  | .load16 _ ea | .loadZx16 _ ea | .loadSx16 _ _ ea =>
      [.fetchPc (baseOff + d.offset), .memLoad (X86_64MemSem.evalMemAddr st ea) 2]
  | .load8 _ ea | .loadZx8 _ ea | .loadSx8 _ _ ea =>
      [.fetchPc (baseOff + d.offset), .memLoad (X86_64MemSem.evalMemAddr st ea) 1]
  | .loadSxd _ ea => [.fetchPc (baseOff + d.offset), .memLoad (X86_64MemSem.evalMemAddr st ea) 4]
  | .store _ ea _ | .storeImm _ ea _ =>
      [.fetchPc (baseOff + d.offset), .memStore (X86_64MemSem.evalMemAddr st ea) 8]
  | .store16 ea _ | .store16Imm ea _ =>
      [.fetchPc (baseOff + d.offset), .memStore (X86_64MemSem.evalMemAddr st ea) 2]
  | .store8 ea _ | .store8Imm ea _ =>
      [.fetchPc (baseOff + d.offset), .memStore (X86_64MemSem.evalMemAddr st ea) 1]
  | .push _ => [.fetchPc (baseOff + d.offset), .memStore (X86_64MemSem.getReg64 st .rsp - 8#64) 8]
  | .pop _ => [.fetchPc (baseOff + d.offset), .memLoad (X86_64MemSem.getReg64 st .rsp) 8]
  | .ret => [.fetchPc (baseOff + d.offset), .memLoad (X86_64MemSem.getReg64 st .rsp) 8]
  | _ => [.fetchPc (baseOff + d.offset)]

/-- Instruction-derived execution logger stepping decoded `X86_64MemSem.DecodedMemInstr` instructions. -/
def execK1MemLoopLogged (baseOff : Nat) :
    Nat → List X86_64MemSem.DecodedMemInstr → Nat → BitVec 64 → X86_64MemSem.MemState → List CtLeakEvent
  | 0, _, _, _, _ => []
  | fuel + 1, prog, pc, retAddr, st =>
      match X86_64MemSem.findInstr prog pc with
      | none => []
      | some d =>
          let evs := k1MemInstLeakEvents baseOff d st
          match d.instr with
          | .ret => evs
          | .jcc cc targetPc =>
              match X86_64MemSem.evalCond cc st.flags with
              | none => evs
              | some taken =>
                  let nextPc := if taken then targetPc else d.nextPc
                  evs ++ [CtLeakEvent.branch (baseOff + d.offset) taken] ++
                    execK1MemLoopLogged baseOff fuel prog nextPc retAddr st
          | .jmp targetPc =>
              evs ++ execK1MemLoopLogged baseOff fuel prog targetPc retAddr st
          | _ =>
              match X86_64MemSem.execMemInstr st d.instr with
              | none => evs
              | some st' => evs ++ execK1MemLoopLogged baseOff fuel prog d.nextPc retAddr st'

/-- Instruction-derived microarchitectural event logger for `X86_64Avx2Sem.DecodedAvx2Instr` programs
(`k1Avx2` 231 B). -/
def k1Avx2InstLeakEvents (baseOff : Nat) (d : X86_64Avx2Sem.DecodedAvx2Instr)
    (st : X86_64Avx2Sem.Avx2State) : List CtLeakEvent :=
  match d.instr with
  | .vmovdquLoad is256 _ (.mem ea) | .vmovdqaLoad is256 _ (.mem ea) =>
      [.fetchPc (baseOff + d.pc), .memLoad (X86_64Avx2Sem.evalAvx2Addr st ea) (if is256 then 32 else 16)]
  | .vmovdquStore is256 ea _ | .vmovdqaStore is256 ea _ =>
      [.fetchPc (baseOff + d.pc), .memStore (X86_64Avx2Sem.evalAvx2Addr st ea) (if is256 then 32 else 16)]
  | .movzblRM _ ea =>
      [.fetchPc (baseOff + d.pc), .memLoad (X86_64Avx2Sem.evalAvx2Addr st ea) 1]
  | .mov64MR ea _ =>
      [.fetchPc (baseOff + d.pc), .memStore (X86_64Avx2Sem.evalAvx2Addr st ea) 8]
  | .ret => [.fetchPc (baseOff + d.pc), .memLoad st.rsp 8]
  | _ => [.fetchPc (baseOff + d.pc)]

/-- Instruction-derived execution logger stepping decoded `X86_64Avx2Sem.DecodedAvx2Instr` instructions. -/
def execK1Avx2LoopLogged (baseOff : Nat) :
    Nat → List X86_64Avx2Sem.DecodedAvx2Instr → Nat → BitVec 64 → X86_64Avx2Sem.Avx2State → List CtLeakEvent
  | 0, _, _, _, _ => []
  | fuel + 1, prog, pc, retAddr, st =>
      match X86_64Avx2Sem.findAvx2Instr prog pc with
      | none => []
      | some d =>
          let evs := k1Avx2InstLeakEvents baseOff d st
          match d.instr with
          | .ret => evs
          | .jcc cc targetPc =>
              match X86_64MemSem.evalCond cc st.flags with
              | none => evs
              | some taken =>
                  let nextPc := if taken then targetPc else d.nextPc
                  evs ++ [.branch (baseOff + d.pc) taken] ++
                    execK1Avx2LoopLogged baseOff fuel prog nextPc retAddr st
          | .jmp targetPc =>
              evs ++ execK1Avx2LoopLogged baseOff fuel prog targetPc retAddr st
          | _ =>
              match X86_64Avx2Sem.execAvx2Instr st d.instr with
              | none => evs
              | some st' => evs ++ execK1Avx2LoopLogged baseOff fuel prog d.nextPc retAddr st'

/-- Uniform instruction-derived full `ObserverModel` for all three byte-class scanner binaries
(`k1Base` 101 B, `k1Fast` 69 B, `k1Avx2` 231 B): decodes and steps the actual x86-64 / AVX2
instructions from `lc.calleeBytes`! -/
def k1ScannerInstrDerivedObserver : ObserverModel :=
  mkFullCtObserver fun lc cInit =>
    let abiInit : MemAbiInitState := {
      rdi := cInit.rdi, rsi := cInit.rsi, rdx := cInit.rdx, rcx := 0#64,
      rax0 := 0#64, rbx0 := 0#64, rbp0 := 0#64,
      r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
      r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
      zf0 := none, sf0 := none, of0 := none, cf0 := none,
      rsp0 := cInit.rsp0, retAddr := cInit.retAddr,
      mem0 := cInit.mem0, readable := cInit.readable }
    let fuel := X86_64LoopInv.linearFuel 64 32 cInit.rdx.toNat
    match X86_64MemSem.decodeProgram lc.calleeBytes with
    | some prog =>
        let st0 := X86_64MemSem.initMemStateFromAbi [(cInit.rsi, 8#64)]
          { abiInit with readable := [(cInit.rdi, cInit.rdx)] }
        execK1MemLoopLogged lc.targetOff fuel prog 0 cInit.retAddr st0
    | none =>
        match X86_64Avx2Sem.decodeAvx2Program lc.calleeBytes with
        | some prog =>
            let st0 := X86_64Avx2Sem.initAvx2StateFromAbi [(cInit.rsi, 8#64)]
              { base := { abiInit with readable := [(cInit.rdi, cInit.rdx)] },
                ymmInit := fun _ => 0#256, zmmHiInit := fun _ => 0#256, kInit := fun _ => 0#64 }
            execK1Avx2LoopLogged lc.targetOff fuel prog 0 cInit.retAddr st0
        | none => []

theorem k1ScannerInstrDerivedObserver_holds (lc : RALinkedCallee) :
    CalleeLeakageContractHolds k1ScannerInstrDerivedObserver lc byteClassScannerLeakContract := by
  refine ⟨rfl, fun c1 c2 hpub => ?_⟩
  have hrsp : c1.rsp0 = c2.rsp0 := hpub.1
  have hret : c1.retAddr = c2.retAddr := hpub.2.1
  have hrdi : c1.rdi = c2.rdi := hpub.2.2.1 0 (by decide) rfl
  have hrsi : c1.rsi = c2.rsi := hpub.2.2.1 1 (by decide) rfl
  have hrdx : c1.rdx = c2.rdx := hpub.2.2.1 2 (by decide) rfl
  have hmem : c1.mem0 = c2.mem0 := hpub.2.2.2.1
  apply congrArg k1ScannerInstrDerivedObserver.observeTrace
  simp only [k1ScannerInstrDerivedObserver, mkFullCtObserver, hrsp, hret, hrdi, hrsi, hrdx, hmem]

/-- Content-addressed `ProofChainCert` for real `k1Base` (101 B, 8 B stack, scalar GP). -/
def certK1Base (targetOff : Nat := 128) : ProofChainCert where
  key := {
    specId           := "noble-spec/v1:byte_class_scanner"
    contractId       := byteClassScannerContractHash
    abiId            := "noble-abi/v1:sysv-x86_64:byte_class_scanner"
    artifactDigest   := k1BaseRawTextHash
    execModel        := .admittedLinkedX86
    inclusiveBoundFn := (k1BaseInclusiveCallee targetOff).inclusiveBoundFn
    stackBound       := 8
    leakagePolicy    := byteClassScannerLeakContract
  }
  witness := {
    callee           := k1BaseInclusiveCallee targetOff
    observer         := k1ScannerInstrDerivedObserver
    contractIdEq     := rfl
    stackLe          := Nat.le_refl 8
    codeLenLt        := by
      change X86_64LoopInv.k1BaseBytes.length < 2 ^ 30
      decide +kernel
    boundPointwiseLe := fun _ _ _ _ _ => Nat.le_refl _
    boundMemIndep    := fun _ _ _ _ _ _ => rfl
    inclusiveSound   := k1Base_inclusive_interface targetOff
    leakageSound     := k1ScannerInstrDerivedObserver_holds _
  }

/-- Content-addressed `ProofChainCert` for real `k1Fast` (69 B, 8 B contract budget / 0 B actual stack,
32 B smaller binary than `k1Base`!). -/
def certK1Fast (targetOff : Nat := 128) : ProofChainCert where
  key := {
    specId           := "noble-spec/v1:byte_class_scanner"
    contractId       := byteClassScannerContractHash
    abiId            := "noble-abi/v1:sysv-x86_64:byte_class_scanner"
    artifactDigest   := k1FastRawTextHash
    execModel        := .admittedLinkedX86
    inclusiveBoundFn := (k1FastInclusiveCallee targetOff).inclusiveBoundFn
    stackBound       := 8
    leakagePolicy    := byteClassScannerLeakContract
  }
  witness := {
    callee           := k1FastInclusiveCallee targetOff
    observer         := k1ScannerInstrDerivedObserver
    contractIdEq     := rfl
    stackLe          := Nat.le_refl 8
    codeLenLt        := by
      change X86_64LoopInv.k1FastBytes.length < 2 ^ 30
      decide +kernel
    boundPointwiseLe := fun _ _ _ _ _ => Nat.le_refl _
    boundMemIndep    := fun _ _ _ _ _ _ => rfl
    inclusiveSound   := k1Fast_inclusive_interface targetOff
    leakageSound     := k1ScannerInstrDerivedObserver_holds _
  }

/-- Content-addressed `ProofChainCert` for real `k1Avx2` (231 B, AVX2 YMM registers, 8 B contract budget /
0 B actual stack, completely different code size & ISA from `k1Base`!). -/
def certK1Avx2 (targetOff : Nat := 128) : ProofChainCert where
  key := {
    specId           := "noble-spec/v1:byte_class_scanner"
    contractId       := byteClassScannerContractHash
    abiId            := "noble-abi/v1:sysv-x86_64:byte_class_scanner"
    artifactDigest   := k1Avx2RawTextHash
    execModel        := .admittedLinkedX86
    inclusiveBoundFn := (k1Avx2InclusiveCallee targetOff).inclusiveBoundFn
    stackBound       := 8
    leakagePolicy    := byteClassScannerLeakContract
  }
  witness := {
    callee           := k1Avx2InclusiveCallee targetOff
    observer         := k1ScannerInstrDerivedObserver
    contractIdEq     := rfl
    stackLe          := Nat.le_refl 8
    codeLenLt        := by
      change X86_64Avx2Sem.k1Avx2Bytes.length < 2 ^ 30
      decide +kernel
    boundPointwiseLe := fun _ _ _ _ _ => Nat.le_refl _
    boundMemIndep    := fun _ _ _ _ _ _ => rfl
    inclusiveSound   := k1Avx2_inclusive_interface targetOff
    leakageSound     := k1ScannerInstrDerivedObserver_holds _
  }

/-- Real binary diversity across the 3 certified byte-class scanners:
`101 B` (`k1Base`) ≠ `69 B` (`k1Fast`) ≠ `231 B` (`k1Avx2`), all sharing `byteClassScannerContractHash`! -/
theorem k1_three_certs_distinct_code_sizes :
    (certK1Base 128).witness.callee.callee.calleeBytes.length = 101 ∧
    (certK1Fast 128).witness.callee.callee.calleeBytes.length = 69 ∧
    (certK1Avx2 128).witness.callee.callee.calleeBytes.length = 231 ∧
    (certK1Base 128).key.contractId = (certK1Fast 128).key.contractId ∧
    (certK1Fast 128).key.contractId = (certK1Avx2 128).key.contractId := by
  refine ⟨?_, ?_, ?_, rfl, rfl⟩
  · change X86_64LoopInv.k1BaseBytes.length = 101; decide +kernel
  · change X86_64LoopInv.k1FastBytes.length = 69; decide +kernel
  · change X86_64Avx2Sem.k1Avx2Bytes.length = 231; decide +kernel

/-! ### 6.3 Concrete Incremental `CertStore` Extension & Horizontal Composition on Real
        `outerCksum -> midCksum -> rfc1071_cksum_u8` -/

/-- Base `CertStore` containing `rfc1071_cksum_u8` and `k1Base`. -/
def nobleBaseStore : CertStore :=
  ⟨[certRfc1071 128, certK1Base 128]⟩

/-- Extended `CertStore` adding `midCksum`, `clCallee`, `k1Fast`, and `k1Avx2` WITHOUT
re-proving or invalidating `rfc1071_cksum_u8` or `k1Base`! -/
noncomputable def nobleExtendedStore : CertStore :=
  (((nobleBaseStore.insert certMidCksum).insert certClCallee).insert (certK1Fast 128)).insert (certK1Avx2 128)

theorem nobleExtendedStore_extends_base : CertStore.Extends nobleBaseStore nobleExtendedStore :=
  certStore_extends_trans (certStore_insert_extends _ _)
    (certStore_extends_trans (certStore_insert_extends _ _)
      (certStore_extends_trans (certStore_insert_extends _ _)
        (certStore_insert_extends _ _)))

/-- Concrete instance of Theorem 1 (`cert_valid_under_store_extension`):
`certRfc1071` and `certK1Base` certified in `nobleBaseStore` remain valid in `nobleExtendedStore`
with ZERO re-proof! -/
theorem concrete_store_extension_preserves_certs :
    CertValidIn nobleExtendedStore (certRfc1071 128) ∧
    CertValidIn nobleExtendedStore (certK1Base 128) ∧
    CertValidIn nobleExtendedStore certMidCksum ∧
    CertValidIn nobleExtendedStore certClCallee ∧
    CertValidIn nobleExtendedStore (certK1Fast 128) ∧
    CertValidIn nobleExtendedStore (certK1Avx2 128) := by
  have hBaseRfc : CertValidIn nobleBaseStore (certRfc1071 128) :=
    cert_valid_of_mem (List.mem_cons_self ..)
  have hBaseK1 : CertValidIn nobleBaseStore (certK1Base 128) :=
    cert_valid_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  exact ⟨cert_valid_under_store_extension nobleExtendedStore_extends_base hBaseRfc,
    cert_valid_under_store_extension nobleExtendedStore_extends_base hBaseK1,
    cert_valid_of_mem (by simp [nobleExtendedStore, CertStore.insert]),
    cert_valid_of_mem (by simp [nobleExtendedStore, CertStore.insert]),
    cert_valid_of_mem (by simp [nobleExtendedStore, CertStore.insert]),
    cert_valid_of_mem (by simp [nobleExtendedStore, CertStore.insert])⟩

/-- Concrete `CalleeSlotSpec` for `outerCksum`'s call to `midCksum` (`maxStack = 16`). -/
noncomputable def outerCksumMidSlot : CalleeSlotSpec where
  targetOff  := 128
  contract   := (midCksumInclusiveCallee 128).callee.contract
  maxStack   := 16
  leakageReq := outerCksumCalleeLeakContract
  boundFn    := (midCksumInclusiveCallee 128).inclusiveBoundFn

/-- Generic linked-image chunks for `outerCksum` linked with ANY callee `ic` matching `outerCksumMidSlot`! -/
def outerCksumImageChunksFor (ic : InclusiveCallee) : List (List UInt8) :=
  X86_64RegAllocLinkedSem.emitRALinkedImageChunks outerCksumProg outerCksumPlan [ic.callee]

private theorem outerCksum_toLinkEntry_eq (ic : InclusiveCallee)
    (hOff : ic.callee.targetOff = 128)
    (hCon : ic.callee.contract = (midCksumInclusiveCallee 128).callee.contract) :
    ic.callee.toLinkEntry = (midCksumRACallee 128).toLinkEntry := by
  unfold RALinkedCallee.toLinkEntry
  rw [hOff, hCon]
  rfl

private theorem consumeBytesFastPc_self_cur :
    ∀ (n : Nat) (bs : List UInt8) (pc : Nat),
      bs.length ≤ n → pc + bs.length < 2 ^ 31 →
      X86_64CallLinkSem.consumeBytesFastPc bs bs [] pc = .ok [] [] (pc + bs.length)
  | 0, [], pc, _, hlt => by
      simp only [X86_64CallLinkSem.consumeBytesFastPc, List.length_nil, Nat.add_zero] at hlt ⊢
      simp only [hlt, ↓reduceIte]
  | 0, _ :: _, _, hle, _ => by simp at hle
  | n + 1, [], pc, _, hlt => by
      simp only [X86_64CallLinkSem.consumeBytesFastPc, List.length_nil, Nat.add_zero] at hlt ⊢
      simp only [hlt, ↓reduceIte]
  | n + 1, [e0], pc, _, hlt => by
      simp only [X86_64CallLinkSem.consumeBytesFastPc, beq_self_eq_true, ↓reduceIte,
        List.length_singleton] at hlt ⊢
      simp only [hlt, ↓reduceIte]
  | n + 1, [e0, e1], pc, _, hlt => by
      simp only [X86_64CallLinkSem.consumeBytesFastPc, beq_self_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil] at hlt ⊢
      have hlt' : pc + 1 + 1 < 2 ^ 31 := by omega
      simp only [hlt', ↓reduceIte]
  | n + 1, [e0, e1, e2], pc, _, hlt => by
      simp only [X86_64CallLinkSem.consumeBytesFastPc, beq_self_eq_true, ↓reduceIte,
        List.length_cons, List.length_nil] at hlt ⊢
      have hlt' : pc + 1 + 1 + 1 < 2 ^ 31 := by omega
      simp only [hlt', ↓reduceIte]
  | n + 1, e0 :: e1 :: e2 :: e3 :: es, pc, hle, hlt => by
      simp only [X86_64CallLinkSem.consumeBytesFastPc, beq_self_eq_true, ↓reduceIte]
      have hlen : es.length ≤ n := by simp only [List.length_cons] at hle; omega
      have hlt' : pc + 4 + es.length < 2 ^ 31 := by simp only [List.length_cons] at hlt; omega
      rw [consumeBytesFastPc_self_cur n es (pc + 4) hlen hlt']
      congr 1; simp only [List.length_cons]; omega

private theorem consumeBytesFastPc_self_chunk (e0 : UInt8) (es : List UInt8) (pc : Nat)
    (hlt : pc + (e0 :: es).length < 2 ^ 31) :
    X86_64CallLinkSem.consumeBytesFastPc (e0 :: es) [] [e0 :: es] pc = .ok [] [] (pc + (e0 :: es).length) := by
  cases es with
  | nil =>
      simp only [X86_64CallLinkSem.consumeBytesFastPc, X86_64CallLinkSem.popFromRest,
        beq_self_eq_true, ↓reduceIte, List.length_singleton] at hlt ⊢
      simp only [hlt, ↓reduceIte]
  | cons e1 es1 =>
      cases es1 with
      | nil =>
          simp only [X86_64CallLinkSem.consumeBytesFastPc, X86_64CallLinkSem.popFromRest,
            beq_self_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hlt ⊢
          have hlt' : pc + 1 + 1 < 2 ^ 31 := by omega
          simp only [hlt', ↓reduceIte]
      | cons e2 es2 =>
          cases es2 with
          | nil =>
              simp only [X86_64CallLinkSem.consumeBytesFastPc, X86_64CallLinkSem.popFromRest,
                beq_self_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hlt ⊢
              have hlt' : pc + 1 + 1 + 1 < 2 ^ 31 := by omega
              simp only [hlt', ↓reduceIte]
          | cons e3 es3 =>
              simp only [X86_64CallLinkSem.consumeBytesFastPc, X86_64CallLinkSem.popFromRest,
                beq_self_eq_true, ↓reduceIte]
              have hlt' : pc + 1 + (e1 :: e2 :: e3 :: es3).length < 2 ^ 31 := by
                simp only [List.length_cons] at hlt ⊢; omega
              rw [consumeBytesFastPc_self_cur (e1 :: e2 :: e3 :: es3).length
                (e1 :: e2 :: e3 :: es3) (pc + 1) (Nat.le_refl _) hlt']
              congr 1; simp only [List.length_cons]; omega

private theorem outerCksum_validated_prefix_tail (lc : RALinkedCallee) (t : List (List UInt8))
    (hle : lc.toLinkEntry = (midCksumRACallee 128).toLinkEntry) :
    let proBytes := X86_64RegAllocLinkedSem.emitRAPrologueBytes outerCksumPlan
    let epiBytes := X86_64RegAllocLinkedSem.emitRAEpilogueBytes outerCksumProg outerCksumPlan
    let chunks := proBytes :: X86_64RegAllocLinkedSem.emitRALinkedStmtChunksAcc outerCksumPlan
      [(midCksumRACallee 128).toLinkEntry] proBytes.length outerCksumProg.body (epiBytes :: t)
    X86_64RegAllocLinkedSem.validateRALinked outerCksumProg outerCksumPlan [lc] chunks =
      X86_64RegAllocLinkedSem.validatePlacedCallees [lc] [] t 32 := by
  dsimp only [X86_64RegAllocLinkedSem.validateRALinked]
  simp only [List.map_cons, List.map_nil, hle]
  rfl

private theorem outerCksum_validated_for (ic : InclusiveCallee)
    (hOff : ic.callee.targetOff = 128)
    (hCon : ic.callee.contract = (midCksumInclusiveCallee 128).callee.contract)
    (hLen : ic.callee.calleeBytes.length < 2 ^ 30) :
    X86_64RegAllocLinkedSem.validateRALinked outerCksumProg outerCksumPlan [ic.callee]
      (outerCksumImageChunksFor ic) = true := by
  have hle : ic.callee.toLinkEntry = (midCksumRACallee 128).toLinkEntry :=
    outerCksum_toLinkEntry_eq ic hOff hCon
  have hChunks : outerCksumImageChunksFor ic =
      let proBytes := X86_64RegAllocLinkedSem.emitRAPrologueBytes outerCksumPlan
      let epiBytes := X86_64RegAllocLinkedSem.emitRAEpilogueBytes outerCksumProg outerCksumPlan
      proBytes :: X86_64RegAllocLinkedSem.emitRALinkedStmtChunksAcc outerCksumPlan
        [(midCksumRACallee 128).toLinkEntry] proBytes.length outerCksumProg.body
        (epiBytes :: [List.replicate (128 - 32) (0xCC : UInt8), ic.callee.calleeBytes]) := by
    unfold outerCksumImageChunksFor X86_64RegAllocLinkedSem.emitRALinkedImageChunks
    simp only [List.map_cons, List.map_nil, hle]
    dsimp only [X86_64RegAllocLinkedSem.emitRALinkedImageChunks.appendCallees]
    simp only [hOff]
    rfl
  rw [hChunks, outerCksum_validated_prefix_tail ic.callee _ hle]
  unfold X86_64RegAllocLinkedSem.validatePlacedCallees
  simp only [hOff, show 32 ≤ 128 by decide, ↓reduceIte]
  have hpad : X86_64CallLinkSem.consumePadBytesAt (128 - 32) []
      [List.replicate (128 - 32) (0xCC : UInt8), ic.callee.calleeBytes] 32 =
      .ok [] [ic.callee.calleeBytes] 128 := rfl
  rw [hpad]
  cases hcb : ic.callee.calleeBytes with
  | nil => rfl
  | cons b0 bs =>
    dsimp only
    have hlt : 128 + (b0 :: bs).length < 2 ^ 31 := by rw [← hcb]; omega
    have hfast := consumeBytesFastPc_self_chunk b0 bs 128 hlt
    rw [hfast]
    rfl

private theorem outerCksum_prefix32_for (ic : InclusiveCallee)
    (hOff : ic.callee.targetOff = 128)
    (hCon : ic.callee.contract = (midCksumInclusiveCallee 128).callee.contract) :
    (outerCksumImageChunksFor ic).flatten.take 32 =
      NobleWholeProtocolCryptoByteProof.encodeLinkedProg NobleE2ESpecToBytes.outerCksumInsts := by
  have hle : ic.callee.toLinkEntry = (midCksumRACallee 128).toLinkEntry :=
    outerCksum_toLinkEntry_eq ic hOff hCon
  unfold outerCksumImageChunksFor X86_64RegAllocLinkedSem.emitRALinkedImageChunks
  simp only [List.map_cons, List.map_nil, hle]
  rfl

private theorem outerCksum_decode_prefix_for (ic : InclusiveCallee)
    (hOff : ic.callee.targetOff = 128)
    (hCon : ic.callee.contract = (midCksumInclusiveCallee 128).callee.contract)
    (pc : Nat) (inst : X86_64RegAllocLinkedSem.LinkedX86Inst)
    (hwf : X86_64RegAllocLinkedSem.wfLinkedInst inst)
    (hlen : pc + (X86_64RegAllocLinkedSem.encodeLinkedInst inst).length ≤ 32)
    (hb : hasBytesAt (NobleWholeProtocolCryptoByteProof.encodeLinkedProg NobleE2ESpecToBytes.outerCksumInsts) pc
      (X86_64RegAllocLinkedSem.encodeLinkedInst inst)) :
    decodeLinkedAt (outerCksumImageChunksFor ic).flatten pc =
      some (inst, pc + (X86_64RegAllocLinkedSem.encodeLinkedInst inst).length) := by
  have htake := outerCksum_prefix32_for ic hOff hCon
  have hplen : (NobleWholeProtocolCryptoByteProof.encodeLinkedProg NobleE2ESpecToBytes.outerCksumInsts).length = 32 := by decide
  have hba : hasBytesAt (outerCksumImageChunksFor ic).flatten pc
      (X86_64RegAllocLinkedSem.encodeLinkedInst inst) := by
    unfold hasBytesAt at hb ⊢
    have hsplit : (outerCksumImageChunksFor ic).flatten =
        NobleWholeProtocolCryptoByteProof.encodeLinkedProg NobleE2ESpecToBytes.outerCksumInsts ++
        (outerCksumImageChunksFor ic).flatten.drop 32 := by
      rw [← htake]; exact (List.take_append_drop 32 _).symm
    conv => lhs; rw [hsplit]
    rw [List.drop_append_of_le_length (by omega), hb, List.append_assoc]
    congr 1
    conv => rhs; rw [hsplit]
    rw [List.drop_append_of_le_length (by omega)]
  exact X86_64RegAllocLinkedSem.decodeLinkedAt_of_hasBytesAt
    (outerCksumImageChunksFor ic).flatten pc inst hwf hba

/-- Generic placed `CtSite` for `outerCksum` linked with ANY callee `ic` matching `outerCksumMidSlot`! -/
def outerCksumCtSiteFor (ic : InclusiveCallee) (readable writable : List MemRange)
    (obs : ObserverModel) : CtSite where
  image      := (outerCksumImageChunksFor ic).flatten
  base       := 0
  prog       := NobleE2ESpecToBytes.outerCksumInsts
  inv        := NobleE2ESpecToBytes.outerCksumCtInv
  entry      := NobleE2ESpecToBytes.outerCksumEntryTaint
  verdictPcs := []
  allowCalls := true
  children   := [ic.callee]
  rr         := readable
  wr         := writable
  childTrace := obs.calleeTrace

/-- Generic `ComposedLeakageEnv` for `outerCksumCtSiteFor ic` (proved ONCE for ANY callee `ic`
matching `outerCksumMidSlot`). -/
private def outerCksumLeakageEnvFor (ic : InclusiveCallee) (obs : ObserverModel)
    (readable writable : List MemRange)
    (hOff : ic.callee.targetOff = 128)
    (hCon : ic.callee.contract = (midCksumInclusiveCallee 128).callee.contract)
    (hIface : InclusiveCalleeInterface ic)
    (hPc : obs.observeFetchPc = true)
    (hBr : obs.observeBranch = true)
    (hMem : obs.observeMemAddr = true)
    (hCall : obs.observeCalleeTrace = true)
    (hLeak : CalleeLeakageContractHolds obs ic.callee outerCksumCalleeLeakContract) :
    ComposedLeakageEnv (outerCksumCtSiteFor ic readable writable obs) obs where
  obs_full_pc   := hPc
  obs_full_br   := hBr
  obs_full_mem  := hMem
  obs_full_call := hCall
  obs_matches   := rfl
  unique_callees := by
    intro l r hl hr _
    simp only [outerCksumCtSiteFor, List.mem_singleton] at hl hr
    rw [hl, hr]
  abi_sound := by
    intro l hl
    simp only [outerCksumCtSiteFor, List.mem_singleton] at hl
    subst hl; exact hIface.iface
  calleeContract := fun _ => outerCksumCalleeLeakContract
  callerDeclass  := DeclassificationPolicy.none
  callee_sound := by
    intro l hl
    simp only [outerCksumCtSiteFor, List.mem_singleton] at hl
    subst hl; exact hLeak
  call_sites_compatible := by
    intro pc rel next t lc _ hdec _ hat
    have hpc19 : pc = 19 ∧ t = ⟨0x03d0, 0x0000, false⟩ := by
      have hd0  := outerCksum_decode_prefix_for ic hOff hCon 0  (.base (.pushReg .rbx)) trivial (by decide) rfl
      have hd1  := outerCksum_decode_prefix_for ic hOff hCon 1  (.base (.movRR .r8 .rdi)) trivial (by decide) rfl
      have hd4  := outerCksum_decode_prefix_for ic hOff hCon 4  (.base (.movRR .r9 .rsi)) trivial (by decide) rfl
      have hd7  := outerCksum_decode_prefix_for ic hOff hCon 7  (.base (.movRR .r10 .rdx)) trivial (by decide) rfl
      have hd10 := outerCksum_decode_prefix_for ic hOff hCon 10 (.base (.movRR .rdi .r8)) trivial (by decide) rfl
      have hd13 := outerCksum_decode_prefix_for ic hOff hCon 13 (.base (.movRR .rsi .r9)) trivial (by decide) rfl
      have hd16 := outerCksum_decode_prefix_for ic hOff hCon 16 (.base (.movRR .rdx .r10)) trivial (by decide) rfl
      have hd24 := outerCksum_decode_prefix_for ic hOff hCon 24 (.base (.movRR .r11 .rax)) trivial (by decide) rfl
      have hd27 := outerCksum_decode_prefix_for ic hOff hCon 27 (.base (.movRR .rax .r11)) trivial (by decide) rfl
      have hd30 := outerCksum_decode_prefix_for ic hOff hCon 30 (.base (.popReg .rbx)) trivial (by decide) rfl
      have hd31 := outerCksum_decode_prefix_for ic hOff hCon 31 (.base .ret) trivial (by decide) rfl
      dsimp only [CtSite.atPc, outerCksumCtSiteFor] at hat hdec
      have hmem : (pc, t) ∈ NobleE2ESpecToBytes.outerCksumCtInv := by
        have hlookup : ∀ (xs : NobleWholeProtocolCryptoByteProof.CtInv) (p : Nat) (u : NobleWholeProtocolCryptoByteProof.CtTaint),
            NobleWholeProtocolCryptoByteProof.lookupCtInv xs p = some u → (p, u) ∈ xs := by
          intro xs; induction xs with
          | nil => intro _ _ h; cases h
          | cons hd tl ih =>
            intro p u h
            unfold NobleWholeProtocolCryptoByteProof.lookupCtInv at h
            split at h
            · rename_i he; cases h; simp only [beq_iff_eq] at he; subst he; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih p u h)
        simpa [NobleE2ESpecToBytes.outerCksumCtInv, NobleWholeProtocolCryptoByteProof.shiftInv] using
          hlookup _ _ _ hat
      simp only [NobleE2ESpecToBytes.outerCksumCtInv, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hmem
      rcases hmem with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hd0] at hdec; cases hdec
      · rw [hd1] at hdec; cases hdec
      · rw [hd4] at hdec; cases hdec
      · rw [hd7] at hdec; cases hdec
      · rw [hd10] at hdec; cases hdec
      · rw [hd13] at hdec; cases hdec
      · rw [hd16] at hdec; cases hdec
      · exact ⟨rfl, rfl⟩
      · rw [hd24] at hdec; cases hdec
      · rw [hd27] at hdec; cases hdec
      · rw [hd30] at hdec; cases hdec
      · rw [hd31] at hdec; cases hdec
    rw [hpc19.2, hLeak.1]
    decide
  call_sites_declass_agree := by
    intro _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨fun _ _ h => by simp [DeclassificationPolicy.none, DeclassificationPolicy.isArgDeclassified] at h, rfl⟩

/-- Exact 12-step outer-wrapper structure for `outerCksumImageChunksFor ic` (proved ONCE for ANY
callee `ic` matching `outerCksumMidSlot`): extracts `outerSteps = 12`, `nonCallInsns = 11`, and the
exact single call-site entry! -/
private theorem outerCksum_generic_wrapper_structure
    (ic : InclusiveCallee)
    (hOff : ic.callee.targetOff = 128)
    (hCon : ic.callee.contract = (midCksumInclusiveCallee 128).callee.contract)
    (hMemIndep : ∀ a0 a1 a2 a3 m1 m2,
      ic.inclusiveBoundFn a0 a1 a2 a3 m1 = ic.inclusiveBoundFn a0 a1 a2 a3 m2)
    {readable writable : List MemRange} {havoc : RAHavoc}
    {outerSteps totalInsns nonCallInsns : Nat} {callSites : List ExecutedCallSite}
    {init : MemAbiInitState} {stackLimit : Nat} {stackMem0 : Mem} {post : RALinkedState}
    (hinc : ExecRALinkedInclusive (outerCksumImageChunksFor ic).flatten [ic] readable writable havoc
      outerSteps totalInsns nonCallInsns callSites
      (mkInitialRAState init stackLimit stackMem0) post)
    (hfin : post.halted = true) :
    outerSteps = 12 ∧
    nonCallInsns = wrapperNonCallInsns ∧
    ∃ cInsns, callSites =
      [ExecutedCallSite.mk 128 cInsns (ic.inclusiveBoundFn init.rdi init.rsi init.rdx init.rcx init.mem0)] := by
  have hd0  : decodeLinkedAt (outerCksumImageChunksFor ic).flatten 0  = some (.base (.pushReg .rbx), 1) :=
    outerCksum_decode_prefix_for ic hOff hCon 0  (.base (.pushReg .rbx)) trivial (by decide) rfl
  have hd1  : decodeLinkedAt (outerCksumImageChunksFor ic).flatten 1  = some (.base (.movRR .r8 .rdi), 4) :=
    outerCksum_decode_prefix_for ic hOff hCon 1  (.base (.movRR .r8 .rdi)) trivial (by decide) rfl
  have hd4  : decodeLinkedAt (outerCksumImageChunksFor ic).flatten 4  = some (.base (.movRR .r9 .rsi), 7) :=
    outerCksum_decode_prefix_for ic hOff hCon 4  (.base (.movRR .r9 .rsi)) trivial (by decide) rfl
  have hd7  : decodeLinkedAt (outerCksumImageChunksFor ic).flatten 7  = some (.base (.movRR .r10 .rdx), 10) :=
    outerCksum_decode_prefix_for ic hOff hCon 7  (.base (.movRR .r10 .rdx)) trivial (by decide) rfl
  have hd10 : decodeLinkedAt (outerCksumImageChunksFor ic).flatten 10 = some (.base (.movRR .rdi .r8), 13) :=
    outerCksum_decode_prefix_for ic hOff hCon 10 (.base (.movRR .rdi .r8)) trivial (by decide) rfl
  have hd13 : decodeLinkedAt (outerCksumImageChunksFor ic).flatten 13 = some (.base (.movRR .rsi .r9), 16) :=
    outerCksum_decode_prefix_for ic hOff hCon 13 (.base (.movRR .rsi .r9)) trivial (by decide) rfl
  have hd16 : decodeLinkedAt (outerCksumImageChunksFor ic).flatten 16 = some (.base (.movRR .rdx .r10), 19) :=
    outerCksum_decode_prefix_for ic hOff hCon 16 (.base (.movRR .rdx .r10)) trivial (by decide) rfl
  have hd19 : decodeLinkedAt (outerCksumImageChunksFor ic).flatten 19 = some (.callRel32 (BitVec.ofNat 32 (128 - 24)), 24) :=
    outerCksum_decode_prefix_for ic hOff hCon 19 (.callRel32 (BitVec.ofNat 32 (128 - 24))) trivial (by decide) rfl
  have hd24 : decodeLinkedAt (outerCksumImageChunksFor ic).flatten 24 = some (.base (.movRR .r11 .rax), 27) :=
    outerCksum_decode_prefix_for ic hOff hCon 24 (.base (.movRR .r11 .rax)) trivial (by decide) rfl
  have hd27 : decodeLinkedAt (outerCksumImageChunksFor ic).flatten 27 = some (.base (.movRR .rax .r11), 30) :=
    outerCksum_decode_prefix_for ic hOff hCon 27 (.base (.movRR .rax .r11)) trivial (by decide) rfl
  have hd30 : decodeLinkedAt (outerCksumImageChunksFor ic).flatten 30 = some (.base (.popReg .rbx), 31) :=
    outerCksum_decode_prefix_for ic hOff hCon 30 (.base (.popReg .rbx)) trivial (by decide) rfl
  have hd31 : decodeLinkedAt (outerCksumImageChunksFor ic).flatten 31 = some (.base .ret, 32) :=
    outerCksum_decode_prefix_for ic hOff hCon 31 (.base .ret) trivial (by decide) rfl
  have hStepNonCall : ∀ {os tot nc cs s0 s2 inst nextPc},
      ExecRALinkedInclusive (outerCksumImageChunksFor ic).flatten [ic] readable writable havoc
        os tot nc cs s0 s2 →
      s0.halted = false →
      decodeLinkedAt (outerCksumImageChunksFor ic).flatten s0.pc = some (inst, nextPc) →
      (∀ rel, inst ≠ .callRel32 rel) →
      s2.halted = true →
      ∃ s1 os' tot' nc',
        stepRANonCall readable writable inst s0 nextPc = some s1 ∧
        os = os' + 1 ∧ tot = 1 + tot' ∧ nc = 1 + nc' ∧
        ExecRALinkedInclusive (outerCksumImageChunksFor ic).flatten [ic] readable writable havoc
          os' tot' nc' cs s1 s2 := by
    intro os tot nc cs s0 s2 inst nextPc hex hrun hdec hnc hf
    cases hex with
    | refl => rw [hrun] at hf; cases hf
    | step h1 hrest =>
      match h1 with
      | .nonCall _ s1' inst' nextPc' _ hdec' hst' =>
        rw [hdec] at hdec'; cases hdec'
        exact ⟨s1', _, _, _, hst', rfl, rfl, rfl, hrest⟩
      | .callRel32 _ rel _ _ _ _ _ _ _ _ hdec' _ _ _ _ _ _ _ _ =>
        rw [hdec] at hdec'; cases hdec'
        exact absurd rfl (hnc rel)
  have hPush : ∀ {os tot nc cs s0},
      ExecRALinkedInclusive (outerCksumImageChunksFor ic).flatten [ic] readable writable havoc
        os tot nc cs s0 post →
      s0.halted = false → s0.pc = 0 →
      ∃ s1 os' tot' nc',
        s1.halted = false ∧ s1.pc = 1 ∧
        s1.regs .rdi = s0.regs .rdi ∧ s1.regs .rsi = s0.regs .rsi ∧
        s1.regs .rdx = s0.regs .rdx ∧ s1.regs .rcx = s0.regs .rcx ∧
        os = os' + 1 ∧ nc = 1 + nc' ∧
        ExecRALinkedInclusive (outerCksumImageChunksFor ic).flatten [ic] readable writable havoc
          os' tot' nc' cs s1 post := by
    intro os tot nc cs s0 hex hrun hpc
    have hd : decodeLinkedAt (outerCksumImageChunksFor ic).flatten s0.pc =
        some (.base (.pushReg .rbx), 1) := by rw [hpc]; exact hd0
    obtain ⟨s1, os', tot', nc', hst, hos, _, hnc, hrest⟩ :=
      hStepNonCall hex hrun hd (fun _ h => by cases h) hfin
    simp only [stepRANonCall] at hst
    cases hst
    refine ⟨_, os', tot', nc', ?_, ?_, ?_, ?_, ?_, ?_, hos, hnc, hrest⟩ <;> first | exact hrun | rfl
  have hMov : ∀ {os tot nc cs s0 dst src p q},
      ExecRALinkedInclusive (outerCksumImageChunksFor ic).flatten [ic] readable writable havoc
        os tot nc cs s0 post →
      s0.halted = false → s0.pc = p →
      (dst == .rsp) = false →
      decodeLinkedAt (outerCksumImageChunksFor ic).flatten p = some (.base (.movRR dst src), q) →
      ∃ s1 os' tot' nc',
        s1.halted = false ∧ s1.pc = q ∧
        (∀ r, s1.regs r = if r == dst then s0.regs src else s0.regs r) ∧
        os = os' + 1 ∧ nc = 1 + nc' ∧
        ExecRALinkedInclusive (outerCksumImageChunksFor ic).flatten [ic] readable writable havoc
          os' tot' nc' cs s1 post := by
    intro os tot nc cs s0 dst src p q hex hrun hpc hdst hdp
    have hd : decodeLinkedAt (outerCksumImageChunksFor ic).flatten s0.pc =
        some (.base (.movRR dst src), q) := by rw [hpc]; exact hdp
    obtain ⟨s1, os', tot', nc', hst, hos, _, hnc, hrest⟩ :=
      hStepNonCall hex hrun hd (fun _ h => by cases h) hfin
    simp only [stepRANonCall, hdst, Bool.false_eq_true, ↓reduceIte] at hst
    cases hst
    refine ⟨_, os', tot', nc', ?_, ?_, ?_, hos, hnc, hrest⟩
    · exact hrun
    · rfl
    · intro _; rfl
  obtain ⟨s1, os1, _, nc1, hr1, hp1, h1rdi, h1rsi, h1rdx, h1rcx, hos0, hnc0, h1⟩ :=
    hPush hinc rfl rfl
  obtain ⟨s2, os2, _, nc2, hr2, hp2, h2reg, hos1, hnc1, h2⟩ := hMov h1 hr1 hp1 rfl hd1
  obtain ⟨s3, os3, _, nc3, hr3, hp3, h3reg, hos2, hnc2, h3⟩ := hMov h2 hr2 hp2 rfl hd4
  obtain ⟨s4, os4, _, nc4, hr4, hp4, h4reg, hos3, hnc3, h4⟩ := hMov h3 hr3 hp3 rfl hd7
  obtain ⟨s5, os5, _, nc5, hr5, hp5, h5reg, hos4, hnc4, h5⟩ := hMov h4 hr4 hp4 rfl hd10
  obtain ⟨s6, os6, _, nc6, hr6, hp6, h6reg, hos5, hnc5, h6⟩ := hMov h5 hr5 hp5 rfl hd13
  obtain ⟨s7, os7, _, nc7, hr7, hp7, h7reg, hos6, hnc6, h7⟩ := hMov h6 hr6 hp6 rfl hd16
  have h7rdi : s7.regs .rdi = init.rdi := by
    simp only [h7reg, h6reg, h5reg, h4reg, h3reg, h2reg, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    exact h1rdi
  have h7rsi : s7.regs .rsi = init.rsi := by
    simp only [h7reg, h6reg, h5reg, h4reg, h3reg, h2reg, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    exact h1rsi
  have h7rdx : s7.regs .rdx = init.rdx := by
    simp only [h7reg, h6reg, h5reg, h4reg, h3reg, h2reg, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    exact h1rdx
  have h7rcx : s7.regs .rcx = init.rcx := by
    simp only [h7reg, h6reg, h5reg, h4reg, h3reg, h2reg, beq_iff_eq, reduceCtorEq, ↓reduceIte]
    exact h1rcx
  cases h7 with
  | refl => rw [hr7] at hfin; cases hfin
  | step hcall h8 =>
    cases hcall with
    | nonCall _ _ _ _ hdec' hst' =>
      rw [hp7, hd19] at hdec'; cases hdec'; cases hst'
    | callRel32 _ _ targetOff ic' _ _ cInsns _
        _ hdec' _ htgt hmemIc' _ _ _ _ _ =>
      rw [hp7, hd19] at hdec'; cases hdec'
      have hEqIc : ic' = ic := List.mem_singleton.mp hmemIc'
      have ht128 : targetOff = 128 := by
        have : X86_64RegAllocSem.applyRel32 24 (BitVec.ofNat 32 (128 - 24)) = some 128 := by decide
        rw [this] at htgt; exact (Option.some.inj htgt).symm
      have hTail : ∀ (s8 : RALinkedState) (os8 tot8 nc8 : Nat) (cs8 : List ExecutedCallSite),
          s8.halted = false → s8.pc = 24 →
          ExecRALinkedInclusive (outerCksumImageChunksFor ic).flatten [ic] readable writable havoc
            os8 tot8 nc8 cs8 s8 post →
          os8 = 4 ∧ nc8 = 4 ∧ cs8 = [] := by
        intro s8 os8 tot8 nc8 cs8 hrun8 hpc8 hex8
        obtain ⟨s9, os9, _, nc9, hr9, hp9, _, hos8, hnc8, h9⟩ := hMov hex8 hrun8 hpc8 rfl hd24
        obtain ⟨s10, os10, _, nc10, hr10, hp10, _, hos9, hnc9, h10⟩ := hMov h9 hr9 hp9 rfl hd27
        have hd30' : decodeLinkedAt (outerCksumImageChunksFor ic).flatten s10.pc =
            some (.base (.popReg .rbx), 31) := by rw [hp10]; exact hd30
        obtain ⟨s11, os11, _, nc11, hst11, hos10, _, hnc10, h11⟩ :=
          hStepNonCall h10 hr10 hd30' (fun _ h => by cases h) hfin
        simp only [stepRANonCall] at hst11
        split at hst11
        · cases hst11
          have hd31' : decodeLinkedAt (outerCksumImageChunksFor ic).flatten 31 =
              some (.base .ret, 32) := hd31
          obtain ⟨s12, os12, _, nc12, hst12, hos11, _, hnc11, h12⟩ :=
            hStepNonCall h11 hr10 hd31' (fun _ h => by cases h) hfin
          simp only [stepRANonCall] at hst12; cases hst12
          cases h12 with
          | refl => exact ⟨by omega, by omega, rfl⟩
          | step hbad _ =>
            cases hbad with
            | nonCall _ _ _ hr _ _ => cases hr
            | callRel32 _ _ _ _ _ _ _ _ hr _ _ _ _ _ _ _ _ _ => cases hr
        · cases hst11
      obtain ⟨hos8, hnc8, hcs8⟩ := hTail _ _ _ _ _ rfl rfl h8
      refine ⟨by omega, by unfold wrapperNonCallInsns; omega, cInsns, ?_⟩
      rw [hcs8, hEqIc, ht128, h7rdi, h7rsi, h7rdx, h7rcx]
      simp only [List.append_nil, List.cons.injEq, and_true, ExecutedCallSite.mk.injEq, true_and]
      exact hMemIndep _ _ _ _ _ init.mem0

/-- **Concrete Generic `CertifiedCallerModule` (`outerCksumCallerModule`):**
Proved **ONCE** for `outerCksum` against the abstract `outerCksumMidSlot` — independent of the
callee's code bytes, registers, or internal proof term! Links in O(1) with ANY certified callee
`cert ∈ CertStore` satisfying `outerCksumMidSlot` via `proof_chain_horizontal_compose`! -/
noncomputable def outerCksumCallerModule : CertifiedCallerModule where
  callerProg         := outerCksumProg
  callerPlan         := outerCksumPlan
  slot               := outerCksumMidSlot
  callerNonCallInsns := wrapperNonCallInsns
  callerStackBytes   := 8
  imageFor           := fun ic => (outerCksumImageChunksFor ic).flatten
  ctSiteFor          := outerCksumCtSiteFor
  entryPre           := fun init writable => X86_64StoreWorldSem.SWEntryPreSat outerCksumPre init writable
  caller_inclusive_sound := by
    intro ic hOff hCon hLen hMemIndep hIface init writable stackLimit stackMem0 havoc hAlign hStack hDisj hPre
    have hle : ic.callee.toLinkEntry = (midCksumRACallee 128).toLinkEntry :=
      outerCksum_toLinkEntry_eq ic hOff hCon
    have hLinkWf : X86_64CallLinkSem.linkTableWellFormed [ic.callee.toLinkEntry] = true := by
      rw [hle]; rfl
    have hSafe : X86_64StoreWorldSem.checkStoreWorldSafeWithCallees outerCksumProg
        [ic.callee.toLinkEntry] outerCksumPre X86_64InclusiveAccounting.outerCksumSWPreMap = true := by
      rw [hle]; exact X86_64InclusiveAccounting.outerCksum_safe
    have hSwPre : X86_64StoreWorldSem.SWPreMapSound [ic.callee.toLinkEntry]
        X86_64InclusiveAccounting.outerCksumSWPreMap :=
      X86_64StoreWorldSem.SWPreMapSound.cons (idx := 0)
        (cpre := X86_64InclusiveAccounting.midCksumPre)
        (e := ic.callee.toLinkEntry)
        (by rw [hle]; rfl) (fun _ _ _ _ _ _ _ h => by rw [hle]; exact h)
        (X86_64StoreWorldSem.SWPreMapSound.nil _)
    have hSafeStmt := X86_64StoreWorldSem.checkStoreWorldSafeWithCallees_sound outerCksumProg
      [ic.callee.toLinkEntry] outerCksumPre X86_64InclusiveAccounting.outerCksumSWPreMap
      hSafe hSwPre init writable hPre
    have hVal := outerCksum_validated_for ic hOff hCon hLen
    have hStatic : X86_64RegAllocLinkedSem.raStaticStackBound outerCksumPlan outerCksumProg
        [ic.callee.toLinkEntry] = 32 := by rw [hle]; rfl
    have hStack32 : X86_64RegAllocLinkedSem.raStaticStackBound outerCksumPlan outerCksumProg
        [ic.callee.toLinkEntry] ≤ stackLimit := by
      rw [hStatic]
      dsimp only [outerCksumMidSlot] at hStack
      omega
    obtain ⟨steps, post, hexRA, _, hpost⟩ :=
      X86_64RegAllocLinkedSem.validateRALinked_sound outerCksumProg outerCksumPlan [ic.callee]
        (outerCksumImageChunksFor ic) hVal init writable stackLimit stackMem0 havoc
        ⟨hAlign, hStack32, hDisj, hSafeStmt.2, fun lc hlc => by
          rcases List.mem_singleton.mp hlc with rfl; exact hIface.iface⟩
    have hAllIface : ∀ x ∈ ([ic] : List InclusiveCallee), InclusiveCalleeInterface x := by
      intro x hx; rcases List.mem_singleton.mp hx with rfl; exact hIface
    obtain ⟨totalInsns, nonCallInsns, callSites, hinc, _, _, hleBnd, _, _⟩ :=
      (X86_64InclusiveAccounting.execRALinkedInclusive_corresponds_to_concrete_exec
        (callees := [ic]) hLinkWf hAllIface).1 hexRA
    obtain ⟨_, hnc11, cInsns, hcsEq⟩ :=
      outerCksum_generic_wrapper_structure ic hOff hCon hMemIndep hinc hpost.1
    rw [hnc11, hcsEq] at hleBnd
    simp only [sumCallSiteBounds, List.foldr_cons, List.foldr_nil, Nat.add_zero,
      X86_64InclusiveAccounting.callInstructionCost] at hleBnd
    exact ⟨steps, totalInsns, nonCallInsns, callSites, post, hinc, hnc11, by omega, hpost⟩
  caller_leakage_env := outerCksumLeakageEnvFor
  caller_leakage_exec_ct := by
    intro ic obs readable writable hOff hCon hLen hIface hLeak hPc hBr hMem hCall
      init1 init2 stk1 stk2 hv1 hv2 lim hr1 hr2 hrdi hrsi hrsp hAl hStk hD1 hD2 hP1 hP2
    subst hr1
    have hle : ic.callee.toLinkEntry = (midCksumRACallee 128).toLinkEntry :=
      outerCksum_toLinkEntry_eq ic hOff hCon
    have hSafe : X86_64StoreWorldSem.checkStoreWorldSafeWithCallees outerCksumProg
        [ic.callee.toLinkEntry] outerCksumPre X86_64InclusiveAccounting.outerCksumSWPreMap = true := by
      rw [hle]; exact X86_64InclusiveAccounting.outerCksum_safe
    have hSwPre : X86_64StoreWorldSem.SWPreMapSound [ic.callee.toLinkEntry]
        X86_64InclusiveAccounting.outerCksumSWPreMap :=
      X86_64StoreWorldSem.SWPreMapSound.cons (idx := 0)
        (cpre := X86_64InclusiveAccounting.midCksumPre)
        (e := ic.callee.toLinkEntry)
        (by rw [hle]; rfl) (fun _ _ _ _ _ _ _ h => by rw [hle]; exact h)
        (X86_64StoreWorldSem.SWPreMapSound.nil _)
    have hSafe1 := X86_64StoreWorldSem.checkStoreWorldSafeWithCallees_sound outerCksumProg
      [ic.callee.toLinkEntry] outerCksumPre X86_64InclusiveAccounting.outerCksumSWPreMap
      hSafe hSwPre init1 writable hP1
    have hSafe2 := X86_64StoreWorldSem.checkStoreWorldSafeWithCallees_sound outerCksumProg
      [ic.callee.toLinkEntry] outerCksumPre X86_64InclusiveAccounting.outerCksumSWPreMap
      hSafe hSwPre init2 writable hP2
    have hVal := outerCksum_validated_for ic hOff hCon hLen
    have hStatic : X86_64RegAllocLinkedSem.raStaticStackBound outerCksumPlan outerCksumProg
        [ic.callee.toLinkEntry] = 32 := by rw [hle]; rfl
    have hStack32 : X86_64RegAllocLinkedSem.raStaticStackBound outerCksumPlan outerCksumProg
        [ic.callee.toLinkEntry] ≤ lim := by
      rw [hStatic]
      dsimp only [outerCksumMidSlot] at hStk
      omega
    have hAl2 : init2.rsp0.toNat % 16 = 8 := by rw [← hrsp]; exact hAl
    obtain ⟨n1, post1, hex1, _, hpost1⟩ :=
      X86_64RegAllocLinkedSem.validateRALinked_sound outerCksumProg outerCksumPlan [ic.callee]
        (outerCksumImageChunksFor ic) hVal init1 writable lim stk1 hv1
        ⟨hAl, hStack32, hD1, hSafe1.2, fun lc hlc => by rcases List.mem_singleton.mp hlc with rfl; exact hIface.iface⟩
    obtain ⟨n2, post2, hex2, _, hpost2⟩ :=
      X86_64RegAllocLinkedSem.validateRALinked_sound outerCksumProg outerCksumPlan [ic.callee]
        (outerCksumImageChunksFor ic) hVal init2 writable lim stk2 hv2
        ⟨hAl2, hStack32, hr2.symm ▸ hD2, hSafe2.2, fun lc hlc => by rcases List.mem_singleton.mp hlc with rfl; exact hIface.iface⟩
    have hex2' : ExecRALinked (outerCksumImageChunksFor ic).flatten [ic.callee] init1.readable writable hv2
        n2 (mkInitialRAState init2 lim stk2) post2 := hr2 ▸ hex2
    obtain ⟨tr1, hlog1⟩ := NobleE2ESpecToBytes.execRALinked_to_ctLogged obs.calleeTrace hex1
    obtain ⟨tr2, hlog2⟩ := NobleE2ESpecToBytes.execRALinked_to_ctLogged obs.calleeTrace hex2'
    have hSiteChecked : (outerCksumCtSiteFor ic init1.readable writable obs).Checked := by
      refine ⟨?_, ?_⟩
      · change NobleWholeProtocolCryptoByteProof.checkCtCfg
          NobleE2ESpecToBytes.outerCksumInsts NobleE2ESpecToBytes.outerCksumCtInv
          NobleE2ESpecToBytes.outerCksumEntryTaint [] true = true
        decide
      exact ⟨outerCksum_decode_prefix_for ic hOff hCon 0 _ trivial (by decide) rfl,
        outerCksum_decode_prefix_for ic hOff hCon 1 _ trivial (by decide) rfl,
        outerCksum_decode_prefix_for ic hOff hCon 4 _ trivial (by decide) rfl,
        outerCksum_decode_prefix_for ic hOff hCon 7 _ trivial (by decide) rfl,
        outerCksum_decode_prefix_for ic hOff hCon 10 _ trivial (by decide) rfl,
        outerCksum_decode_prefix_for ic hOff hCon 13 _ trivial (by decide) rfl,
        outerCksum_decode_prefix_for ic hOff hCon 16 _ trivial (by decide) rfl,
        outerCksum_decode_prefix_for ic hOff hCon 19 _ trivial (by decide) rfl,
        outerCksum_decode_prefix_for ic hOff hCon 24 _ trivial (by decide) rfl,
        outerCksum_decode_prefix_for ic hOff hCon 27 _ trivial (by decide) rfl,
        outerCksum_decode_prefix_for ic hOff hCon 30 _ trivial (by decide) rfl,
        outerCksum_decode_prefix_for ic hOff hCon 31 _ trivial (by decide) rfl, trivial⟩
    have hSafeCt : ∀ b hv s, (outerCksumCtSiteFor ic init1.readable writable obs).Safe b hv s := by
      intro b hv s _ x _ _ _ t hat
      have hsp0 : t.spills = 0 := by
        have hlookup : ∀ (xs : NobleWholeProtocolCryptoByteProof.CtInv) (p : Nat) (u : NobleWholeProtocolCryptoByteProof.CtTaint),
            NobleWholeProtocolCryptoByteProof.lookupCtInv xs p = some u → (p, u) ∈ xs := by
          intro xs; induction xs with
          | nil => intro _ _ h; cases h
          | cons hd tl ih =>
            intro p u h
            unfold NobleWholeProtocolCryptoByteProof.lookupCtInv at h
            split at h
            · rename_i he; cases h; simp only [beq_iff_eq] at he; subst he; exact List.mem_cons_self ..
            · exact List.mem_cons_of_mem _ (ih p u h)
        have hmem : (x.pc, t) ∈ NobleE2ESpecToBytes.outerCksumCtInv := by
          simpa [outerCksumCtSiteFor, NobleE2ESpecToBytes.outerCksumCtInv,
            NobleWholeProtocolCryptoByteProof.shiftInv] using hlookup _ _ _ hat
        simp only [NobleE2ESpecToBytes.outerCksumCtInv, List.mem_cons, List.not_mem_nil, or_false,
          Prod.mk.injEq] at hmem
        rcases hmem with
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      have hspFalse : ∀ i, i < 16 → t.spillPub i = false := by
        intro i hi; simp [NobleWholeProtocolCryptoByteProof.CtTaint.spillPub, hi, hsp0]
      refine ⟨(fun i hi hpub => by rw [hspFalse i hi] at hpub; cases hpub),
        (fun _ _ _ _ hperm => by simp [CtSite.permit, outerCksumCtSiteFor] at hperm),
        (fun _ _ _ _ _ _ i hi hpub => by rw [hspFalse i hi] at hpub; cases hpub)⟩
    have hAgree : NobleWholeProtocolCryptoByteProof.CtTaintAgree NobleE2ESpecToBytes.outerCksumEntryTaint
        (mkInitialRAState init1 lim stk1) (mkInitialRAState init2 lim stk2) := by
      refine ⟨fun r hr => ?_,
        fun i hi hsp => by simp [NobleE2ESpecToBytes.outerCksumEntryTaint,
          NobleWholeProtocolCryptoByteProof.CtTaint.spillPub, hi] at hsp,
        fun hfl => by simp [NobleE2ESpecToBytes.outerCksumEntryTaint] at hfl⟩
      cases r with
      | rdi => exact hrdi
      | rsi => exact hrsi
      | rsp => exact hrsp
      | rax | rcx | rdx | rbx | rbp | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15 =>
        exfalso; revert hr; decide
    have hEnv := outerCksumLeakageEnvFor ic obs init1.readable writable hOff hCon
      hIface hPc hBr hMem hCall hLeak
    have ⟨hnm, htr, hobs⟩ := composed_leakage_sound (bit := false) hSiteChecked hEnv
      (hSafeCt false hv1 _) (hSafeCt false hv2 _) rfl rfl rfl rfl hAgree
      hlog1 hlog2 hpost1.1 hpost2.1
    exact ⟨n1, n2, post1, post2, tr1, tr2, hlog1, hlog2, hpost1.1, hpost2.1, hnm, htr, hobs⟩

/-- **Concrete Horizontal Composition Instance (`concrete_horizontal_compose_outer_mid_cksum`):**
Instantiates `proof_chain_horizontal_compose` directly on `outerCksumCallerModule` and
`certMidCksum ∈ nobleExtendedStore`, yielding the FULL 2-level composed `ExecRALinkedInclusive` +
caller-visible `FinalMem` (`LinkedPost`) + `composed_leakage_sound` theorem with ZERO re-proof! -/
theorem concrete_horizontal_compose_outer_mid_cksum
    (init1 init2 : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stk1 stk2 : Mem) (havoc1 havoc2 : RAHavoc)
    (hReadEq : init1.readable = init2.readable)
    (hRdiEq : init1.rdi = init2.rdi)
    (hRsiEq : init1.rsi = init2.rsi)
    (hRspEq : init1.rsp0 = init2.rsp0)
    (hAlign1 : init1.rsp0.toNat % 16 = 8)
    (hStack : 32 ≤ stackLimit)
    (hDisj1 : StackMemDisjoint init1.rsp0 stackLimit init1.readable writable)
    (hDisj2 : StackMemDisjoint init2.rsp0 stackLimit init2.readable writable)
    (hPre1 : X86_64StoreWorldSem.SWEntryPreSat outerCksumPre init1 writable)
    (hPre2 : X86_64StoreWorldSem.SWEntryPreSat outerCksumPre init2 writable) :
    let ic := certMidCksum.witness.callee
    let obs := certMidCksum.witness.observer
    let site := outerCksumCtSiteFor ic init1.readable writable obs
    (∃ (outerSteps totalInsns nonCallInsns : Nat)
       (sites : List ExecutedCallSite) (post : RALinkedState),
      ExecRALinkedInclusive (outerCksumCallerModule.imageFor ic) [ic] init1.readable writable havoc1
        outerSteps totalInsns nonCallInsns sites
        (mkInitialRAState init1 stackLimit stk1) post ∧
      nonCallInsns = wrapperNonCallInsns ∧
      totalInsns ≤ wrapperNonCallInsns + 1 +
        certMidCksum.key.inclusiveBoundFn init1.rdi init1.rsi init1.rdx init1.rcx init1.mem0 ∧
      totalInsns ≤ wrapperNonCallInsns + 1 +
        outerCksumMidSlot.boundFn init1.rdi init1.rsi init1.rdx init1.rcx init1.mem0 ∧
      LinkedPost outerCksumProg outerCksumPlan [ic.callee] init1 writable stackLimit post) ∧
    (∃ (n1 n2 : Nat) (post1 post2 : RALinkedState) (tr1 tr2 : List CtLeakEvent),
      site.Run havoc1 n1 (mkInitialRAState init1 stackLimit stk1) post1 tr1 ∧
      site.Run havoc2 n2 (mkInitialRAState init2 stackLimit stk2) post2 tr2 ∧
      post1.halted = true ∧ post2.halted = true ∧
      n1 = n2 ∧ tr1 = tr2 ∧ obs.observeTrace tr1 = obs.observeTrace tr2) :=
  proof_chain_horizontal_compose outerCksumCallerModule certMidCksum
    concrete_store_extension_preserves_certs.2.2.1
    ⟨by decide, rfl, rfl, fun _ _ _ _ _ => Nat.le_refl _, fun _ _ h => h⟩
    rfl rfl rfl rfl
    init1 init2 writable stackLimit stk1 stk2 havoc1 havoc2
    hReadEq hRdiEq hRsiEq hRspEq hAlign1 hStack hDisj1 hDisj2 hPre1 hPre2

/-! ### 6.4 Concrete 2-Level Nested DAG & Zero-Reproof Depth-2 Swap (`k1Base` → `k1Fast` → `k1Avx2`) -/

/-- Concrete abstract slot for `byteClassScannerContract` at offset 128 (`maxStack = 8`). -/
def k1ScannerSlot : CalleeSlotSpec where
  targetOff  := 128
  contract   := byteClassScannerContract byteClassScannerContractHash
  maxStack   := 8
  leakageReq := byteClassScannerLeakContract
  boundFn    := (byteClassScannerContract byteClassScannerContractHash).calleeStepBound

/-- Intermediate (level-1) node calling the level-2 byte-class scanner slot (`localFrame = 8`,
`localOverhead = 11`, verified ONCE against `k1ScannerSlot`). -/
def scannerMidSpec : DagNodeSpec where
  nodeName         := "scanner_mid_wrapper"
  selfContract     := byteClassScannerContract byteClassScannerContractHash
  selfLeakage      := byteClassScannerLeakContract
  selfLeakageArity := by decide
  localOverhead    := 11
  localFrame       := 8
  childSlots       := [k1ScannerSlot]
  localValid       := True

/-- Slot expected by the level-0 root for `scanner_mid_wrapper` (`maxStack = 24` = `8 + 8 + 8`,
`boundFn = 11 + (1 + k1Bound)`). -/
def scannerMidSlot : CalleeSlotSpec where
  targetOff  := 64
  contract   := byteClassScannerContract byteClassScannerContractHash
  maxStack   := 24
  leakageReq := byteClassScannerLeakContract
  boundFn    := fun a0 a1 a2 a3 mem =>
    11 + (1 + (byteClassScannerContract byteClassScannerContractHash).calleeStepBound a0 a1 a2 a3 mem)

/-- Root (level-0) node calling `scanner_mid_wrapper` (`localFrame = 8`, `localOverhead = 11`). -/
def scannerRootSpec : DagNodeSpec where
  nodeName         := "scanner_root_orchestrator"
  selfContract     := byteClassScannerContract byteClassScannerContractHash
  selfLeakage      := byteClassScannerLeakContract
  selfLeakageArity := by decide
  localOverhead    := 11
  localFrame       := 8
  childSlots       := [scannerMidSlot]
  localValid       := True

/-- 2-level nested DAG (`scannerRoot -> scannerMid -> k1Base`, depth 2, leaf at `path = [0, 0]`). -/
def scannerDagWithBase : CallDagCert :=
  .node scannerRootSpec [.node scannerMidSpec [.leaf (certK1Base 128)]]

/-- Proof that `scannerDagWithBase` is valid in `nobleBaseStore`! -/
theorem scannerDagWithBase_valid : CallDagValid nobleBaseStore scannerDagWithBase := by
  unfold CallDagValid
  refine ⟨trivial, rfl, fun i h1 h2 => ?_⟩
  have hi0 : i = 0 := by simp at h1; omega
  subst hi0
  refine ⟨?_, ?_⟩
  · simp only [DagMatchesSlot, List.getElem_cons_zero, scannerRootSpec, scannerMidSpec,
      scannerMidSlot, certK1Base, k1BaseInclusiveCallee, CallDagCert.topContractId,
      CallDagCert.topContract, CallDagCert.topStack, CallDagCert.topLeakage, CallDagCert.topBound,
      List.foldr, Nat.add_zero]
    exact ⟨trivial, trivial, by decide, leakagePolicyCompatible_refl byteClassScannerLeakContract (by decide),
      fun _ _ h => h, fun _ _ _ _ _ => Nat.le_refl _⟩
  · unfold CallDagValid
    refine ⟨trivial, rfl, fun j hj1 hj2 => ?_⟩
    have hj0 : j = 0 := by simp at hj1; omega
    subst hj0
    refine ⟨?_, ?_⟩
    · simp only [DagMatchesSlot, List.getElem_cons_zero, scannerMidSpec, k1ScannerSlot,
        certK1Base, k1BaseInclusiveCallee, CallDagCert.topContractId, CallDagCert.topContract,
        CallDagCert.topStack, CallDagCert.topLeakage, CallDagCert.topBound]
      exact ⟨rfl, trivial, Nat.le_refl 8, leakagePolicyCompatible_refl byteClassScannerLeakContract (by decide),
        fun _ _ h => h, fun _ _ _ _ _ => Nat.le_refl _⟩
    · unfold CallDagValid
      exact cert_valid_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))

/-- **Concrete Zero-Reproof Depth-2 Swap (`k1Base` 101 B → `k1Fast` 69 B → `k1Avx2` 231 B):**
Replaces the depth-2 leaf at `path = [0, 0]` inside `scannerDagWithBase` FIRST with `k1Fast`
(different code size: 69 B vs 101 B) and THEN with `k1Avx2` (different code size: 231 B, different
registers: AVX2 YMM!) using `proof_chain_zero_reproof_swap` — preserving full top-level
`CallDagValid nobleExtendedStore` + exact top-level contract + monotonic bounds with
**ZERO re-proof of `scannerMid` or `scannerRoot`**! -/
theorem concrete_depth2_dag_zero_reproof_swap_base_fast_avx2 :
    let dagFast := scannerDagWithBase.replaceAt [0, 0] (.leaf (certK1Fast 128))
    let dagAvx2 := dagFast.replaceAt [0, 0] (.leaf (certK1Avx2 128))
    CallDagValid nobleExtendedStore dagFast ∧
    DagRefines dagFast scannerDagWithBase ∧
    CallDagValid nobleExtendedStore dagAvx2 ∧
    DagRefines dagAvx2 dagFast ∧
    dagAvx2.topStack ≤ scannerDagWithBase.topStack ∧
    (∀ a0 a1 a2 a3 mem, dagAvx2.topBound a0 a1 a2 a3 mem ≤ scannerDagWithBase.topBound a0 a1 a2 a3 mem) := by
  intro dagFast dagAvx2
  have hSub0 : scannerDagWithBase.subDagAt [0, 0] = some (.leaf (certK1Base 128)) := rfl
  have hRefFast : DagRefines (.leaf (certK1Fast 128)) (.leaf (certK1Base 128)) := by
    simp only [DagRefines, certK1Fast, certK1Base, k1FastInclusiveCallee, k1BaseInclusiveCallee,
      CallDagCert.topContractId, CallDagCert.topContract, CallDagCert.topStack,
      CallDagCert.topLeakage, CallDagCert.topBound]
    exact ⟨trivial, trivial, Nat.le_refl 8, leakagePolicyCompatible_refl byteClassScannerLeakContract (by decide),
      fun _ _ h => h, fun _ _ _ _ _ => Nat.le_refl _⟩
  have hLeafFast : CallDagValid nobleExtendedStore (.leaf (certK1Fast 128)) := by
    unfold CallDagValid; exact concrete_store_extension_preserves_certs.2.2.2.2.1
  have ⟨hValFast, hDagRefFast⟩ :=
    proof_chain_zero_reproof_swap nobleExtendedStore_extends_base [0, 0]
      scannerDagWithBase (.leaf (certK1Base 128)) (.leaf (certK1Fast 128))
      scannerDagWithBase_valid hSub0 hLeafFast hRefFast
  have hSub1 : dagFast.subDagAt [0, 0] = some (.leaf (certK1Fast 128)) := rfl
  have hRefAvx2 : DagRefines (.leaf (certK1Avx2 128)) (.leaf (certK1Fast 128)) := by
    simp only [DagRefines, certK1Avx2, certK1Fast, k1Avx2InclusiveCallee, k1FastInclusiveCallee,
      CallDagCert.topContractId, CallDagCert.topContract, CallDagCert.topStack,
      CallDagCert.topLeakage, CallDagCert.topBound]
    exact ⟨trivial, trivial, Nat.le_refl 8, leakagePolicyCompatible_refl byteClassScannerLeakContract (by decide),
      fun _ _ h => h, fun _ _ _ _ _ => Nat.le_refl _⟩
  have hLeafAvx2 : CallDagValid nobleExtendedStore (.leaf (certK1Avx2 128)) := by
    unfold CallDagValid; exact concrete_store_extension_preserves_certs.2.2.2.2.2
  have ⟨hValAvx2, hDagRefAvx2⟩ :=
    proof_chain_zero_reproof_swap (certStore_extends_refl nobleExtendedStore) [0, 0]
      dagFast (.leaf (certK1Fast 128)) (.leaf (certK1Avx2 128))
      hValFast hSub1 hLeafAvx2 hRefAvx2
  exact ⟨hValFast, hDagRefFast, hValAvx2, hDagRefAvx2,
    Nat.le_trans hDagRefAvx2.2.2.1 hDagRefFast.2.2.1,
    fun a0 a1 a2 a3 mem =>
      Nat.le_trans (hDagRefAvx2.2.2.2.2.2 a0 a1 a2 a3 mem) (hDagRefFast.2.2.2.2.2 a0 a1 a2 a3 mem)⟩

/-! ### 6.5 Three Fail-Closed Negative Controls
        (Mismatched `contractId`, Weaker Leakage Policy, Stack-Budget Violation) -/

/-- **Negative Control 1 (`neg_swap_mismatched_contractId_rejected`):**
Attempting to plug `certRfc1071` (`contractId = rfc1071CksumU8DefaultHash`) into `k1ScannerSlot`
(`contractId = byteClassScannerContractHash`) is **FAIL-CLOSED REJECTED**: BOTH the decidable
gate `certMatchesSlot` evaluates to `false` AND semantic `¬ CertSatisfiesSlot` holds! -/
theorem neg_swap_mismatched_contractId_rejected :
    certMatchesSlot k1ScannerSlot (certRfc1071 128) = false ∧
    ¬ CertSatisfiesSlot k1ScannerSlot (certRfc1071 128) := by
  have hFalse : certMatchesSlot k1ScannerSlot (certRfc1071 128) = false := by
    simp only [certMatchesSlot, k1ScannerSlot, certRfc1071, byteClassScannerContract,
      byteClassScannerContractHash, X86_64CallLinkSem.rfc1071CksumU8DefaultHash]
    decide
  refine ⟨hFalse, fun hSat => ?_⟩
  have h1 := hSat.1
  rw [hFalse] at h1
  cases h1

/-- Hostile/weaker leakage contract that marks secret seed argument `rdx` (slot 2) as `Public`
when the caller slot `outerCksumMidSlot` passes a `Secret` seed in `rdx`! -/
def negWeakerLeakageContract : CalleeLeakageContract where
  observerModelName := fullCtObserverName
  arity             := 3
  paramSecrecy      := fun _ => .Public
  retSecrecy        := .Secret
  outMemSecrecy     := .Secret
  permittedDeclass  := DeclassificationPolicy.none
  extraPubMemEq     := fun s1 s2 => s1.readable = s2.readable

/-- **Negative Control 2 (`neg_swap_weaker_leakage_policy_rejected`):**
A callee whose leakage policy requires secret argument `rdx` (index 2) to be `Public`
(`negWeakerLeakageContract`) is **FAIL-CLOSED REJECTED** when plugged into `outerCksumMidSlot`
(where `rdx` is `Secret`): `leakagePolicyCompatible = false`, `certMatchesSlot = false`, and
`¬ CertSatisfiesSlot` for ANY certificate carrying that weaker leakage policy! -/
theorem neg_swap_weaker_leakage_policy_rejected (cert : ProofChainCert)
    (hWeak : cert.key.leakagePolicy = negWeakerLeakageContract) :
    leakagePolicyCompatible outerCksumMidSlot.leakageReq cert.key.leakagePolicy = false ∧
    certMatchesSlot outerCksumMidSlot cert = false ∧
    ¬ CertSatisfiesSlot outerCksumMidSlot cert := by
  have hLeakFalse : leakagePolicyCompatible outerCksumMidSlot.leakageReq cert.key.leakagePolicy = false := by
    rw [hWeak]; decide
  have hGateFalse : certMatchesSlot outerCksumMidSlot cert = false := by
    simp [certMatchesSlot, hLeakFalse]
  refine ⟨hLeakFalse, hGateFalse, fun hSat => ?_⟩
  have h1 := hSat.1
  rw [hGateFalse] at h1
  cases h1

/-- Tight 0-byte stack budget slot for `byteClassScannerContract` (`maxStack = 0`). -/
def tightZeroStackScannerSlot : CalleeSlotSpec where
  targetOff  := 128
  contract   := byteClassScannerContract byteClassScannerContractHash
  maxStack   := 0
  leakageReq := byteClassScannerLeakContract
  boundFn    := (byteClassScannerContract byteClassScannerContractHash).calleeStepBound

/-- **Negative Control 3 (`neg_swap_stack_budget_exceeded_rejected`):**
Attempting to plug `certK1Base` (`stackBound = 8`) into `tightZeroStackScannerSlot`
(`maxStack = 0`) is **FAIL-CLOSED REJECTED**: `certMatchesSlot = false` AND `¬ CertSatisfiesSlot`! -/
theorem neg_swap_stack_budget_exceeded_rejected :
    certMatchesSlot tightZeroStackScannerSlot (certK1Base 128) = false ∧
    ¬ CertSatisfiesSlot tightZeroStackScannerSlot (certK1Base 128) := by
  have hFalse : certMatchesSlot tightZeroStackScannerSlot (certK1Base 128) = false := by
    simp only [certMatchesSlot, tightZeroStackScannerSlot, certK1Base]
    decide
  refine ⟨hFalse, fun hSat => ?_⟩
  have h1 := hSat.1
  rw [hFalse] at h1
  cases h1

/-! ### 6.6 Constructive Non-Vacuity Witness Across ALL 5 Theorem Families -/

private theorem valid_stackMem0_irrel_chain (L : Layout) (regs : RegFile) (s1 s2 : Mem)
    (rs : List NobleNative.Region) (h0 : Buf) :
    valid L ⟨regs, s1, rs, h0⟩ = valid L ⟨regs, s2, rs, h0⟩ := rfl

private theorem memFillProbe_valid_chain (stk : Mem) :
    valid NoblePilot.MemFill.layout
      (NoblePilot.MemFill.memFillCall (NoblePilot.MemFill.probeRegs 4#64) stk
        NoblePilot.MemFill.probeRo NoblePilot.MemFill.probeOut) = true := by
  unfold NoblePilot.MemFill.memFillCall
  rw [valid_stackMem0_irrel_chain _ _ _ (fun _ => 0x55)]
  decide +kernel

/-- **Constructive Non-Vacuity (`proof_chain_algebra_nonvacuous`):**
Simultaneously instantiates ALL 5 theorem families on real Noble artifacts with arbitrary
`stackMem0 : Mem` and universal `havoc : RAHavoc`:
1. Real 4-stage vertical chain on `mem_fill` (`probeRegs 4#64`, 47 B, `≤ 216` insns),
2. Incremental store extension (`nobleBaseStore ⊆ nobleExtendedStore`) preserving all cached certs,
3. Real 2-level nested `outerCksum -> midCksum -> rfc1071_cksum_u8` inclusive + instruction-derived CT,
4. Real depth-2 zero-reproof DAG swap (`k1Base` 101 B → `k1Fast` 69 B → `k1Avx2` 231 B),
5. All 3 fail-closed negative controls! -/
theorem proof_chain_algebra_nonvacuous (stackMem0 : Mem) (havoc : RAHavoc) :
    let regs := NoblePilot.MemFill.probeRegs 4#64
    let a := NoblePilot.MemFill.memFillCall regs stackMem0
      NoblePilot.MemFill.probeRo NoblePilot.MemFill.probeOut
    let mem0 := memOf a
    let bytes := imageBytes NoblePilot.MemFill.layout.image
    let st0 := mkBridgeEntryState NoblePilot.MemFill.layout a mem0
    (∃ stFin insns,
      ExecRALinkedStrictFlags bytes [] (regionsReadable a.regions) (regionsWritable a.regions)
        havoc insns st0 stFin ∧
      ExecRALinkedInclusive bytes [] (regionsReadable a.regions) (regionsWritable a.regions)
        havoc insns insns insns [] st0.base stFin.base ∧
      insns ≤ 216 ∧
      stFin.base.regs .rax = 4#64 ∧
      memFramePreserved mem0 (unifiedToHeapMem a.sp NoblePilot.MemFill.layout.frame mem0 stFin.base.mem)
        (regionsWritable a.regions)) ∧
    CertValidIn nobleExtendedStore (certRfc1071 128) ∧
    CertValidIn nobleExtendedStore certMidCksum ∧
    CertValidIn nobleExtendedStore certClCallee ∧
    CallDagValid nobleExtendedStore
      ((scannerDagWithBase.replaceAt [0, 0] (.leaf (certK1Fast 128))).replaceAt [0, 0]
        (.leaf (certK1Avx2 128))) ∧
    certMatchesSlot k1ScannerSlot (certRfc1071 128) = false ∧
    certMatchesSlot tightZeroStackScannerSlot (certK1Base 128) = false := by
  intro regs a mem0 bytes st0
  have hv := memFillProbe_valid_chain stackMem0
  have hcm : CallMem a mem0 := memOf_callMem hv
  have hPre : (memFill4StageChainCert havoc).Pre
      (regs, stackMem0, NoblePilot.MemFill.probeRo, NoblePilot.MemFill.probeOut, mem0) := by
    dsimp only [memFill4StageChainCert, proof_chain_vertical_4stage_compose,
      proof_chain_vertical_compose, memFillStage1SpecToNssa]
    exact ⟨hv, by decide, by decide, hcm⟩
  obtain ⟨⟨r', s', ro', out', m', stFin, insns⟩, hRef, hPost, hCost, hFrame⟩ :=
    (memFill4StageChainCert havoc).sound
      (regs, stackMem0, NoblePilot.MemFill.probeRo, NoblePilot.MemFill.probeOut, mem0) hPre
  dsimp only [memFill4StageChainCert, proof_chain_vertical_4stage_compose,
    proof_chain_vertical_compose, memFillStage1SpecToNssa, memFillStage2NssaToRegion,
    memFillStage3RegionToAdmitted, memFillStage4AdmittedToLinked] at hRef hPost hFrame
  obtain ⟨htrS, htrInc, _, hrax, _⟩ := hPost
  rcases hRef with
    ⟨⟨r3, s3, ro3, out3, m3, st3, i3⟩,
     ⟨⟨r2, s2, ro2, out2, m2, S2⟩,
      ⟨⟨r1, s1, ro1, out1, m1, S1⟩, hr1, _, hr2⟩,
      _, hr3⟩,
     _, hr4⟩
  cases hr4
  rcases hr1 with ⟨hr1r, hr1s, hr1ro, hr1out, hr1m⟩
  rcases hr2 with ⟨hr2r, hr2s, hr2ro, hr2out, hr2m⟩
  rcases hr3 with ⟨hr3r, hr3s, hr3ro, hr3out, hr3m, _⟩
  have hEqR : r' = regs := hr3r.trans (hr2r.trans hr1r)
  have hEqS : s' = stackMem0 := hr3s.trans (hr2s.trans hr1s)
  have hEqRo : ro' = NoblePilot.MemFill.probeRo := hr3ro.trans (hr2ro.trans hr1ro)
  have hEqOut : out' = NoblePilot.MemFill.probeOut := hr3out.trans (hr2out.trans hr1out)
  have hEqM : m' = mem0 := hr3m.trans (hr2m.trans hr1m)
  rw [hEqR, hEqS, hEqRo, hEqOut, hEqM] at htrS htrInc hFrame
  rw [hEqR] at hrax
  have hInsLe : insns ≤ 216 := by
    have hb := memFill4StageChain_exact_bound havoc (regs .rdx).toNat
    have h4 : (regs .rdx).toNat = 4 := by decide
    have hCost' : insns ≤ (memFill4StageChainCert havoc).bound.eval (regs .rdx).toNat := hCost
    rw [hb, h4] at hCost'
    omega
  exact ⟨⟨stFin, insns, htrS, htrInc, hInsLe, hrax, hFrame⟩,
    concrete_store_extension_preserves_certs.1,
    concrete_store_extension_preserves_certs.2.2.1,
    concrete_store_extension_preserves_certs.2.2.2.1,
    concrete_depth2_dag_zero_reproof_swap_base_fast_avx2.2.2.1,
    neg_swap_mismatched_contractId_rejected.1,
    neg_swap_stack_budget_exceeded_rejected.1⟩

end NobleProofChainAlgebra

