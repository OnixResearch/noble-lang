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
    4. `callDagValid_derives_real_interface` & `proof_chain_zero_reproof_swap` (Real Code-Backed
       Arbitrary-Depth Sub-Module Substitution — ZERO unconstrained `localValid : Prop`!):
       Every internal DAG node carries a REAL verified x86-64 `DagCallerModule` (non-empty machine
       code prefix, non-empty `childSlots`, universal `validateRALinked` + `ExecRALinkedInclusive`
       + `LinkedPost` + `ComposedLeakageEnv` + `composed_leakage_sound` + interface-lifting proofs).
       `callDagValid_derives_real_interface` inductively derives a concrete `InclusiveCalleeInterface`
       + instruction-derived `CalleeLeakageContractHolds` for the root; replacing ANY leaf/sub-DAG
       at depth `k` (`path : List Nat`) with a certified refinement preserves `CallDagValid`,
       `DagRefines`, real derived `DagRealInterface`, and root machine-code execution + CT with
       ZERO re-proof of ancestors or sibling modules.
    5. Concrete Instantiations + Constructive Non-Vacuity + 4 Fail-Closed Negative Controls:
       - Concrete 4-stage vertical chain on real `mem_fill` (`Spec → NSSA → RegionMachine → AdmittedX86 → AdmittedLinkedX86`)
         explicitly wiring `NoblePilot.MemFill.memFillSpec` in Stage 1 and transporting exact fill-byte
         & preservation postconditions to final x86-64 memory (`memFill4StageChain_preserves_memFillSpec`)
       - Concrete `CertStore` entries for real `rfc1071_cksum_u8` (188 B, 0 B stack, instruction-derived CT),
         `midCksum` (316 B, 8 B stack, instruction-derived CT), `clLinkedImage` (`clPlacedCallee`, 16 B, 0 B stack),
         and `k1Base` (101 B, 8 B stack) / `k1Fast` (69 B, 0 B stack) / `k1Avx2` (231 B, 0 B stack)
         with true secret-memory instruction-derived CT (`k1Base_ct_holds`, `k1Fast_ct_holds`, `k1Avx2_ct_holds`)
       - Concrete real code-backed depth-2 DAGs: `cksumDepth2Dag` (`outerCksum -> midCksum -> rfc1071_cksum_u8`)
         and `scannerDagWithBase` (`scannerOuter -> scannerMid -> k1Base` → `k1Fast` → `k1Avx2` zero-reproof swap)
       - Constructive non-vacuity (`proof_chain_algebra_nonvacuous`) with arbitrary `stackMem0 : Mem`
         and universal `havoc : RAHavoc`
       - Four fail-closed negative controls rejecting mismatched `contractId`, weaker leakage policy,
         stack-budget violation, and forged empty/uncertified/wrong-contract DAG nodes.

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
  codeBytesCap     : Nat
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
  codeLenLe        : callee.callee.calleeBytes.length ≤ key.codeBytesCap
  codeCapLt        : key.codeBytesCap < 2 ^ 30
  codeNonEmpty     : callee.callee.calleeBytes ≠ []
  boundPointwiseLe : ∀ rdi rsi rdx rcx mem,
    callee.inclusiveBoundFn rdi rsi rdx rcx mem ≤ key.inclusiveBoundFn rdi rsi rdx rcx mem
  boundMemIndep    : ∀ rdi rsi rdx rcx m1 m2,
    callee.inclusiveBoundFn rdi rsi rdx rcx m1 = callee.inclusiveBoundFn rdi rsi rdx rcx m2
  inclusiveSound   : InclusiveCalleeInterface callee
  obsFullPc        : observer.observeFetchPc = true
  obsFullBr        : observer.observeBranch = true
  obsFullMem       : observer.observeMemAddr = true
  obsFullCall      : observer.observeCalleeTrace = true
  leakageSound     : CalleeLeakageContractHolds observer callee.callee key.leakagePolicy

theorem ProofChainWitness.codeLenLt {key : ProofChainKey} (w : ProofChainWitness key) :
    w.callee.callee.calleeBytes.length < 2 ^ 30 :=
  Nat.lt_of_le_of_lt w.codeLenLe w.codeCapLt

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
  targetOff    : Nat
  contract     : CalleeContract
  maxStack     : Nat
  maxCodeBytes : Nat
  leakageReq   : CalleeLeakageContract
  boundFn      : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → Nat

/-- Decidable fast admission gate checking whether a cached `ProofChainCert` in `CertStore`
matches a caller slot's `(contractId, maxStack, maxCodeBytes, leakagePolicy)`!
Fail-closed: returns `false` on mismatched `contractId`, stack-budget overrun, code-budget overrun,
or weaker leakage policy. -/
def certMatchesSlot (slot : CalleeSlotSpec) (cert : ProofChainCert) : Bool :=
  (cert.key.contractId == slot.contract.fnHash) &&
  decide (cert.key.stackBound ≤ slot.maxStack) &&
  decide (cert.key.codeBytesCap ≤ slot.maxCodeBytes) &&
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
    SECTION 5: Real Code-Backed Arbitrary-Depth `k`-Level Call Tree / DAG &
               Zero-Reproof Sub-Module Substitution (`proof_chain_zero_reproof_swap`)
    ============================================================================ -/

/-- Semantic satisfaction of an ordered list of abstract `CalleeSlotSpec`s by a matching list of
real placed `InclusiveCallee`s and instruction-derived full `ObserverModel`s. -/
def ChildrenSatisfySlots (slots : List CalleeSlotSpec)
    (ics : List InclusiveCallee) (obss : List ObserverModel) : Prop :=
  ics.length = slots.length ∧
  obss.length = slots.length ∧
  ∀ (i : Nat) (h1 : i < ics.length) (h2 : i < obss.length) (h3 : i < slots.length),
    let sl := slots[i]'h3
    let ic := ics[i]'h1
    let obs := obss[i]'h2
    ic.callee.targetOff = sl.targetOff ∧
    ic.callee.contract = sl.contract ∧
    ic.callee.contract.calleeStackBytes ≤ sl.maxStack ∧
    ic.callee.calleeBytes.length ≤ sl.maxCodeBytes ∧
    ic.callee.calleeBytes ≠ [] ∧
    (∀ a0 a1 a2 a3 m1 m2, ic.inclusiveBoundFn a0 a1 a2 a3 m1 = ic.inclusiveBoundFn a0 a1 a2 a3 m2) ∧
    (∀ a0 a1 a2 a3 m, ic.inclusiveBoundFn a0 a1 a2 a3 m ≤ sl.boundFn a0 a1 a2 a3 m) ∧
    InclusiveCalleeInterface ic ∧
    obs.observeFetchPc = true ∧
    obs.observeBranch = true ∧
    obs.observeMemAddr = true ∧
    obs.observeCalleeTrace = true ∧
    CalleeLeakageContractHolds obs ic.callee sl.leakageReq

/-- A real, code-backed verified internal caller module in an arbitrary-depth `k`-level call
tree/DAG. There is NO unconstrained `localValid : Prop`: every `DagCallerModule` carries:
- Concrete non-empty caller x86-64 machine bytes (`callerPrefixBytes ≠ []`),
- Concrete non-empty abstract child slot specifications (`childSlots ≠ []`),
- Universal machine-checked proofs (proved ONCE against abstract `childSlots`, NEVER seeing any
  child's code bytes, registers, or internal proof term!) certifying:
  1. Validated linked x86-64 image bytes (`validateRALinked = true`, embedding `callerPrefixBytes`,
     within static code budget `localCodeOverhead + ∑ sl.maxCodeBytes < 2^30`),
  2. Full `ExecRALinkedInclusive` + `LinkedPost` (`FinalMem`, ABI restoration, inclusive step bound),
  3. Full `ComposedLeakageEnv` + `composed_leakage_sound` constant-time trace equality,
  4. Real derived `InclusiveCallee` (`InclusiveCalleeInterface`) and full instruction-derived
     `ObserverModel` (`CalleeLeakageContractHolds`) for the node itself! -/
structure DagCallerModule where
  nodeName             : String
  callerProg           : X86_64StoreWorldSem.StoreWorldProg
  callerPlan           : RALinkedPlan
  callerTargetOff      : Nat
  callerPrefixBytes    : List UInt8
  callerPrefixNonEmpty : callerPrefixBytes ≠ []
  selfContract         : CalleeContract
  selfLeakage          : CalleeLeakageContract
  selfLeakageArity     : selfLeakage.arity ≤ 4
  localOverhead        : Nat
  localFrame           : Nat
  localCodeOverhead    : Nat
  childSlots           : List CalleeSlotSpec
  childSlotsNonEmpty   : childSlots ≠ []
  codeBudgetLt         : localCodeOverhead + childSlots.foldr (fun sl acc => sl.maxCodeBytes + acc) 0 < 2 ^ 30
  entryPre             : MemAbiInitState → List MemRange → Prop
  imageChunksFor       : List InclusiveCallee → List (List UInt8)
  ctSiteFor            : List InclusiveCallee → List ObserverModel → List MemRange → List MemRange → CtSite
  siteObsFor           : List InclusiveCallee → List ObserverModel → ObserverModel
  liftCallee           : (ics : List InclusiveCallee) → (∀ c ∈ ics, InclusiveCalleeInterface c) → InclusiveCallee
  liftObserver         : List InclusiveCallee → List ObserverModel → ObserverModel
  caller_code_bound :
    ∀ (ics : List InclusiveCallee) (obss : List ObserverModel),
      ChildrenSatisfySlots childSlots ics obss →
      X86_64RegAllocLinkedSem.validateRALinked callerProg callerPlan
        (ics.map InclusiveCallee.callee) (imageChunksFor ics) = true ∧
      (imageChunksFor ics).flatten.take callerPrefixBytes.length = callerPrefixBytes ∧
      (imageChunksFor ics).flatten.length ≤
        localCodeOverhead + ics.foldr (fun c acc => c.callee.calleeBytes.length + acc) 0
  caller_inclusive_sound :
    ∀ (ics : List InclusiveCallee) (obss : List ObserverModel),
      ChildrenSatisfySlots childSlots ics obss →
      ∀ (init : MemAbiInitState) (writable : List MemRange)
        (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc),
        init.rsp0.toNat % 16 = 8 →
        localFrame + ics.foldr (fun c acc => Nat.max (8 + c.callee.contract.calleeStackBytes) acc) 0 ≤ stackLimit →
        StackMemDisjoint init.rsp0 stackLimit init.readable writable →
        entryPre init writable →
        ∃ (outerSteps totalInsns nonCallInsns : Nat)
          (sites : List ExecutedCallSite) (post : RALinkedState),
          ExecRALinkedInclusive (imageChunksFor ics).flatten ics init.readable writable havoc
            outerSteps totalInsns nonCallInsns sites
            (mkInitialRAState init stackLimit stackMem0) post ∧
          nonCallInsns = localOverhead ∧
          totalInsns ≤ localOverhead +
            ics.foldr (fun c acc => 1 + c.inclusiveBoundFn init.rdi init.rsi init.rdx init.rcx init.mem0 + acc) 0 ∧
          LinkedPost callerProg callerPlan (ics.map InclusiveCallee.callee) init writable stackLimit post
  caller_ct_sound :
    ∀ (ics : List InclusiveCallee) (obss : List ObserverModel),
      ChildrenSatisfySlots childSlots ics obss →
      ∀ (readable writable : List MemRange)
        (init1 init2 : MemAbiInitState) (stk1 stk2 : Mem) (havoc1 havoc2 : RAHavoc)
        (stackLimit : Nat),
        init1.readable = readable → init2.readable = readable →
        selfLeakage.pubEq init1 init2 →
        init1.rsp0.toNat % 16 = 8 →
        localFrame + ics.foldr (fun c acc => Nat.max (8 + c.callee.contract.calleeStackBytes) acc) 0 ≤ stackLimit →
        StackMemDisjoint init1.rsp0 stackLimit readable writable →
        StackMemDisjoint init2.rsp0 stackLimit readable writable →
        entryPre init1 writable → entryPre init2 writable →
        let site := ctSiteFor ics obss readable writable
        let siteObs := siteObsFor ics obss
        site.Checked ∧
        Nonempty (ComposedLeakageEnv site siteObs) ∧
        ∃ (n1 n2 : Nat) (post1 post2 : RALinkedState) (tr1 tr2 : List CtLeakEvent),
          site.Run havoc1 n1 (mkInitialRAState init1 stackLimit stk1) post1 tr1 ∧
          site.Run havoc2 n2 (mkInitialRAState init2 stackLimit stk2) post2 tr2 ∧
          post1.halted = true ∧ post2.halted = true ∧
          n1 = n2 ∧ tr1 = tr2 ∧ siteObs.observeTrace tr1 = siteObs.observeTrace tr2
  caller_derives_interface :
    ∀ (ics : List InclusiveCallee) (obss : List ObserverModel)
      (_hSat : ChildrenSatisfySlots childSlots ics obss)
      (hIfaces : ∀ c ∈ ics, InclusiveCalleeInterface c),
      let selfIc := liftCallee ics hIfaces
      let selfObs := liftObserver ics obss
      selfIc.callee.targetOff = callerTargetOff ∧
      selfIc.callee.contract = selfContract ∧
      selfIc.callee.calleeBytes = (imageChunksFor ics).flatten ∧
      selfIc.callee.contract.calleeStackBytes ≤
        localFrame + ics.foldr (fun c acc => Nat.max (8 + c.callee.contract.calleeStackBytes) acc) 0 ∧
      (∀ a0 a1 a2 a3 m,
        selfIc.inclusiveBoundFn a0 a1 a2 a3 m ≤
          localOverhead + ics.foldr (fun c acc => 1 + c.inclusiveBoundFn a0 a1 a2 a3 m + acc) 0) ∧
      (∀ a0 a1 a2 a3 m1 m2,
        selfIc.inclusiveBoundFn a0 a1 a2 a3 m1 = selfIc.inclusiveBoundFn a0 a1 a2 a3 m2) ∧
      InclusiveCalleeInterface selfIc ∧
      selfObs.observeFetchPc = true ∧
      selfObs.observeBranch = true ∧
      selfObs.observeMemAddr = true ∧
      selfObs.observeCalleeTrace = true ∧
      CalleeLeakageContractHolds selfObs selfIc.callee selfLeakage

/-- Inductive `k`-level real code-backed compositional call tree/DAG certificate:
- `.leaf cert`: a certified leaf module in `CertStore` with real machine bytes, real
  `InclusiveCalleeInterface`, and real `CalleeLeakageContractHolds`,
- `.node caller children`: a REAL verified x86-64 `DagCallerModule` calling `children` (each of
  which is itself an arbitrary-depth `CallDagCert`, supporting arbitrary fan-out and arbitrary depth `k`!). -/
inductive CallDagCert where
  | leaf (cert : ProofChainCert) : CallDagCert
  | node (caller : DagCallerModule) (children : List CallDagCert) : CallDagCert

/-- Top-level exported target offset of any `CallDagCert`. -/
def CallDagCert.topTargetOff : CallDagCert → Nat
  | .leaf cert     => cert.witness.callee.callee.targetOff
  | .node caller _ => caller.callerTargetOff

/-- Top-level exported `CalleeContract` of any `CallDagCert`. -/
def CallDagCert.topContract : CallDagCert → CalleeContract
  | .leaf cert     => cert.witness.callee.callee.contract
  | .node caller _ => caller.selfContract

/-- Top-level exported `contractId` (`fnHash`) of any `CallDagCert`. -/
def CallDagCert.topContractId : CallDagCert → String
  | .leaf cert     => cert.key.contractId
  | .node caller _ => caller.selfContract.fnHash

/-- Top-level exported `CalleeLeakageContract` of any `CallDagCert`. -/
def CallDagCert.topLeakage : CallDagCert → CalleeLeakageContract
  | .leaf cert     => cert.key.leakagePolicy
  | .node caller _ => caller.selfLeakage

/-- Worst-case cumulative call-tree stack usage in bytes:
- leaf: `cert.key.stackBound`,
- internal node: `caller.localFrame + max_{c ∈ children} (8 + c.topStack)`
  (charging 8 bytes for the x86-64 `call` return address push on each edge!). -/
def CallDagCert.topStack : CallDagCert → Nat
  | .leaf cert        => cert.key.stackBound
  | .node caller kids => caller.localFrame + kids.foldr (fun c acc => Nat.max (8 + c.topStack) acc) 0

/-- Worst-case cumulative call-tree code-size budget in bytes:
- leaf: `cert.key.codeBytesCap`,
- internal node: `caller.localCodeOverhead + ∑_{c ∈ children} c.topCodeCap`. -/
def CallDagCert.topCodeCap : CallDagCert → Nat
  | .leaf cert        => cert.key.codeBytesCap
  | .node caller kids => caller.localCodeOverhead + kids.foldr (fun c acc => c.topCodeCap + acc) 0

/-- Cumulative inclusive native-instruction upper bound over the entire `k`-level call tree/DAG
at arguments `(rdi, rsi, rdx, rcx, mem)`:
- leaf: `cert.key.inclusiveBoundFn rdi rsi rdx rcx mem`,
- internal node: `caller.localOverhead + ∑_{c ∈ children} (1 + c.topBound rdi rsi rdx rcx mem)`
  (charging `callInstructionCost = 1` per call edge plus every child's full inclusive bound!). -/
def CallDagCert.topBound (d : CallDagCert) (rdi rsi rdx rcx : BitVec 64) (mem : Mem) : Nat :=
  match d with
  | .leaf cert        => cert.key.inclusiveBoundFn rdi rsi rdx rcx mem
  | .node caller kids =>
      caller.localOverhead + kids.foldr (fun c acc => 1 + c.topBound rdi rsi rdx rcx mem + acc) 0

/-- Edge-compatibility predicate between an abstract `CalleeSlotSpec` and a child `CallDagCert`
(depends ONLY on the child's exported summary `(topTargetOff, topContractId, topContract, topStack,
topCodeCap, topLeakage, topBound)`, NEVER on the child's bytes, registers, or internal proof!). -/
def DagMatchesSlot (slot : CalleeSlotSpec) (sub : CallDagCert) : Prop :=
  sub.topTargetOff = slot.targetOff ∧
  sub.topContractId = slot.contract.fnHash ∧
  sub.topContract = slot.contract ∧
  sub.topStack ≤ slot.maxStack ∧
  sub.topCodeCap ≤ slot.maxCodeBytes ∧
  leakagePolicyCompatible slot.leakageReq sub.topLeakage = true ∧
  (∀ s1 s2, slot.leakageReq.extraPubMemEq s1 s2 → sub.topLeakage.extraPubMemEq s1 s2) ∧
  (∀ rdi rsi rdx rcx mem,
    sub.topBound rdi rsi rdx rcx mem ≤ slot.boundFn rdi rsi rdx rcx mem)

/-- Semantic refinement relation between two `CallDagCert`s (`DagRefines newSub oldSub`):
`newSub` can replace `oldSub` anywhere in ANY `k`-level call tree/DAG with ZERO re-proof of
the caller, parent, ancestors, or sibling modules whenever:
1. Same exported `targetOff`, `contractId`, and `CalleeContract`,
2. Equal or tighter cumulative stack budget (`newSub.topStack ≤ oldSub.topStack`),
3. Equal or tighter cumulative code budget (`newSub.topCodeCap ≤ oldSub.topCodeCap`),
4. Equal or stronger leakage policy (`leakagePolicyCompatible oldSub.topLeakage newSub.topLeakage = true`
   and `oldSub.topLeakage.extraPubMemEq → newSub.topLeakage.extraPubMemEq`),
5. Equal or tighter pointwise inclusive native-instruction bound (`newSub.topBound ≤ oldSub.topBound`).
Notice that actual code size within the cap (e.g., 101 B → 69 B → 231 B under a 64 KiB cap),
instruction sequence, register allocation (scalar GP vs AVX2 YMM), and internal sub-DAG shape are
completely unconstrained! -/
def DagRefines (newSub oldSub : CallDagCert) : Prop :=
  newSub.topTargetOff = oldSub.topTargetOff ∧
  newSub.topContractId = oldSub.topContractId ∧
  newSub.topContract = oldSub.topContract ∧
  newSub.topStack ≤ oldSub.topStack ∧
  newSub.topCodeCap ≤ oldSub.topCodeCap ∧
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
   href.2.2.1.trans hslot.2.2.1,
   Nat.le_trans href.2.2.2.1 hslot.2.2.2.1,
   Nat.le_trans href.2.2.2.2.1 hslot.2.2.2.2.1,
   leakagePolicyCompatible_trans hslot.2.2.2.2.2.1 href.2.2.2.2.2.1,
   fun s1 s2 h => href.2.2.2.2.2.2.1 s1 s2 (hslot.2.2.2.2.2.2.1 s1 s2 h),
   fun a0 a1 a2 a3 m => Nat.le_trans (href.2.2.2.2.2.2.2 a0 a1 a2 a3 m) (hslot.2.2.2.2.2.2.2 a0 a1 a2 a3 m)⟩

/-- Inductive system-wide validity of a `k`-level real code-backed `CallDagCert` in a `CertStore`:
- `.leaf cert`: `CertValidIn store cert` holds (certified in `store` with real machine bytes,
  real `InclusiveCalleeInterface`, and real `CalleeLeakageContractHolds`),
- `.node caller kids`: `kids.length = caller.childSlots.length`, EVERY child `kids[i]` satisfies
  `DagMatchesSlot caller.childSlots[i] kids[i]`, AND EVERY child is recursively `CallDagValid store kids[i]`.
  (Every `caller : DagCallerModule` already carries real machine-code proofs — zero `localValid : Prop`!) -/
def CallDagValid (store : CertStore) : CallDagCert → Prop
  | .leaf cert        => CertValidIn store cert
  | .node caller kids =>
      kids.length = caller.childSlots.length ∧
      (∀ (i : Nat) (h1 : i < kids.length) (h2 : i < caller.childSlots.length),
        DagMatchesSlot (caller.childSlots[i]'h2) (kids[i]'h1) ∧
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
  | .node caller kids, hval => by
      unfold CallDagValid at hval ⊢
      rcases hval with ⟨hlen, hkids⟩
      refine ⟨hlen, fun i h1 h2 =>
        ⟨(hkids i h1 h2).1, callDagValid_under_store_extension hext (kids[i]'h1) (hkids i h1 h2).2⟩⟩
termination_by dag => sizeOf dag
decreasing_by
  have hmem : kids[i]'h1 ∈ kids := List.getElem_mem h1
  have hlt : sizeOf (kids[i]'h1) < sizeOf kids := List.sizeOf_lt_of_mem hmem
  simp_wf; omega

/-- Real machine-code interface & constant-time leakage contract derived for any `CallDagCert`:
binds concrete non-empty x86-64 machine bytes (`ic.callee.calleeBytes ≠ []`), real
`InclusiveCalleeInterface ic`, real instruction-derived full `ObserverModel`, and real
`CalleeLeakageContractHolds obs ic.callee dag.topLeakage` with `calleeStackBytes ≤ dag.topStack`
and `inclusiveBoundFn ≤ dag.topBound`. -/
def DagRealInterface (dag : CallDagCert) (ic : InclusiveCallee) (obs : ObserverModel) : Prop :=
  ic.callee.targetOff = dag.topTargetOff ∧
  ic.callee.contract = dag.topContract ∧
  ic.callee.contract.fnHash = dag.topContractId ∧
  ic.callee.contract.calleeStackBytes ≤ dag.topStack ∧
  ic.callee.calleeBytes.length ≤ dag.topCodeCap ∧
  dag.topCodeCap < 2 ^ 30 ∧
  ic.callee.calleeBytes ≠ [] ∧
  (∀ a0 a1 a2 a3 m, ic.inclusiveBoundFn a0 a1 a2 a3 m ≤ dag.topBound a0 a1 a2 a3 m) ∧
  (∀ a0 a1 a2 a3 m1 m2, ic.inclusiveBoundFn a0 a1 a2 a3 m1 = ic.inclusiveBoundFn a0 a1 a2 a3 m2) ∧
  InclusiveCalleeInterface ic ∧
  obs.observeFetchPc = true ∧
  obs.observeBranch = true ∧
  obs.observeMemAddr = true ∧
  obs.observeCalleeTrace = true ∧
  CalleeLeakageContractHolds obs ic.callee dag.topLeakage

private theorem callDagValid_derives_children :
    ∀ (slots : List CalleeSlotSpec) (kids : List CallDagCert),
      kids.length = slots.length →
      (∀ (i : Nat) (h1 : i < kids.length) (h2 : i < slots.length),
        DagMatchesSlot (slots[i]'h2) (kids[i]'h1) ∧
        ∃ (ic : InclusiveCallee) (obs : ObserverModel), DagRealInterface (kids[i]'h1) ic obs) →
      ∃ (ics : List InclusiveCallee) (obss : List ObserverModel),
        ChildrenSatisfySlots slots ics obss ∧
        (∀ c ∈ ics, InclusiveCalleeInterface c) ∧
        ics.foldr (fun c acc => Nat.max (8 + c.callee.contract.calleeStackBytes) acc) 0 ≤
          kids.foldr (fun c acc => Nat.max (8 + c.topStack) acc) 0 ∧
        ics.foldr (fun c acc => c.callee.calleeBytes.length + acc) 0 ≤
          kids.foldr (fun c acc => c.topCodeCap + acc) 0 ∧
        kids.foldr (fun c acc => c.topCodeCap + acc) 0 ≤
          slots.foldr (fun sl acc => sl.maxCodeBytes + acc) 0 ∧
        (∀ a0 a1 a2 a3 m,
          ics.foldr (fun c acc => 1 + c.inclusiveBoundFn a0 a1 a2 a3 m + acc) 0 ≤
            kids.foldr (fun c acc => 1 + c.topBound a0 a1 a2 a3 m + acc) 0)
  | [], [], _, _ =>
      ⟨[], [], ⟨rfl, rfl, (fun _ h1 _ _ => by cases h1)⟩, (fun _ h => by cases h),
        Nat.le_refl 0, Nat.le_refl 0, Nat.le_refl 0, fun _ _ _ _ _ => Nat.le_refl 0⟩
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | sl :: sls, k :: ks, hlen, hEach => by
      have h0 := hEach 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      rcases h0 with ⟨hMatch0, ic0, obs0, hReal0⟩
      obtain ⟨ics', obss', hSat', hIf', hStk', hCodeLen', hCodeSlot', hBnd'⟩ :=
        callDagValid_derives_children sls ks (Nat.succ.inj hlen)
          (fun i h1 h2 => hEach (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      refine ⟨ic0 :: ics', obs0 :: obss', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨congrArg Nat.succ hSat'.1, congrArg Nat.succ hSat'.2.1, fun i h1 h2 h3 => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          refine ⟨hReal0.1.trans hMatch0.1,
            hReal0.2.1.trans hMatch0.2.2.1,
            Nat.le_trans hReal0.2.2.2.1 hMatch0.2.2.2.1,
            Nat.le_trans hReal0.2.2.2.2.1 hMatch0.2.2.2.2.1,
            hReal0.2.2.2.2.2.2.1,
            hReal0.2.2.2.2.2.2.2.2.1,
            fun a0 a1 a2 a3 m =>
              Nat.le_trans (hReal0.2.2.2.2.2.2.2.1 a0 a1 a2 a3 m)
                (hMatch0.2.2.2.2.2.2.2 a0 a1 a2 a3 m),
            hReal0.2.2.2.2.2.2.2.2.2.1,
            hReal0.2.2.2.2.2.2.2.2.2.2.1,
            hReal0.2.2.2.2.2.2.2.2.2.2.2.1,
            hReal0.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hReal0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            leakagePolicyCompatible_sound hMatch0.2.2.2.2.2.1 hMatch0.2.2.2.2.2.2.1
              hReal0.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
        | succ j =>
          exact hSat'.2.2 j (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2)
            (Nat.lt_of_succ_lt_succ h3)
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hReal0.2.2.2.2.2.2.2.2.2.1
        · exact hIf' c hc'
      · simp only [List.foldr_cons]
        exact Nat.max_le.mpr
          ⟨Nat.le_trans (Nat.add_le_add_left hReal0.2.2.2.1 8) (Nat.le_max_left _ _),
           Nat.le_trans hStk' (Nat.le_max_right _ _)⟩
      · simp only [List.foldr_cons]
        exact Nat.add_le_add hReal0.2.2.2.2.1 hCodeLen'
      · simp only [List.foldr_cons]
        exact Nat.add_le_add hMatch0.2.2.2.2.1 hCodeSlot'
      · intro a0 a1 a2 a3 m
        simp only [List.foldr_cons]
        have h0b := hReal0.2.2.2.2.2.2.2.1 a0 a1 a2 a3 m
        have hrb := hBnd' a0 a1 a2 a3 m
        omega

/-- **Structural Derivation Theorem (`callDagValid_derives_real_interface`):**
By structural induction on ANY valid `k`-level `CallDagCert`, `CallDagValid store dag` constructs
a REAL placed `InclusiveCallee` (non-empty validated x86-64 machine bytes, `InclusiveCalleeInterface`)
and a REAL instruction-derived full `ObserverModel` (`CalleeLeakageContractHolds`) for the root
node matching `dag.topTargetOff`, `dag.topContract`, `dag.topStack`, `dag.topCodeCap`, `dag.topBound`,
and `dag.topLeakage` — with ZERO unconstrained `Prop`s and ZERO empty-code nodes! -/
theorem callDagValid_derives_real_interface
    {store : CertStore} :
    ∀ (dag : CallDagCert),
      CallDagValid store dag →
      ∃ (ic : InclusiveCallee) (obs : ObserverModel), DagRealInterface dag ic obs
  | .leaf cert, hval => by
      unfold CallDagValid at hval
      refine ⟨cert.witness.callee, cert.witness.observer, ?_⟩
      simp only [DagRealInterface, CallDagCert.topTargetOff, CallDagCert.topContract,
        CallDagCert.topContractId, CallDagCert.topStack, CallDagCert.topCodeCap,
        CallDagCert.topBound, CallDagCert.topLeakage]
      exact ⟨trivial, trivial, hval.2.1, hval.2.2.1, cert.witness.codeLenLe, cert.witness.codeCapLt,
        cert.witness.codeNonEmpty,
        hval.2.2.2.1, cert.witness.boundMemIndep, hval.2.2.2.2.1,
        cert.witness.obsFullPc, cert.witness.obsFullBr, cert.witness.obsFullMem,
        cert.witness.obsFullCall, hval.2.2.2.2.2⟩
  | .node caller kids, hval => by
      unfold CallDagValid at hval
      rcases hval with ⟨hlen, hkids⟩
      obtain ⟨ics, obss, hSat, hIfaces, hStkLe, hCodeLenLe, hCodeSlotLe, hBndLe⟩ :=
        callDagValid_derives_children caller.childSlots kids hlen (fun i h1 h2 =>
          ⟨(hkids i h1 h2).1, callDagValid_derives_real_interface (kids[i]'h1) (hkids i h1 h2).2⟩)
      have hCode := caller.caller_code_bound ics obss hSat
      have hDer := caller.caller_derives_interface ics obss hSat hIfaces
      have hNonEmpty : (caller.imageChunksFor ics).flatten ≠ [] := by
        intro hnil
        have htake := hCode.2.1
        rw [hnil, List.take_nil] at htake
        exact caller.callerPrefixNonEmpty htake.symm
      refine ⟨caller.liftCallee ics hIfaces, caller.liftObserver ics obss, ?_⟩
      simp only [DagRealInterface, CallDagCert.topTargetOff, CallDagCert.topContract,
        CallDagCert.topContractId, CallDagCert.topStack, CallDagCert.topCodeCap,
        CallDagCert.topBound, CallDagCert.topLeakage]
      exact ⟨hDer.1, hDer.2.1, congrArg CalleeContract.fnHash hDer.2.1,
        Nat.le_trans hDer.2.2.2.1 (Nat.add_le_add_left hStkLe caller.localFrame),
        by rw [hDer.2.2.1]; exact Nat.le_trans hCode.2.2 (Nat.add_le_add_left hCodeLenLe caller.localCodeOverhead),
        Nat.lt_of_le_of_lt (Nat.add_le_add_left hCodeSlotLe caller.localCodeOverhead) caller.codeBudgetLt,
        by rw [hDer.2.2.1]; exact hNonEmpty,
        fun a0 a1 a2 a3 m =>
          Nat.le_trans (hDer.2.2.2.2.1 a0 a1 a2 a3 m)
            (Nat.add_le_add_left (hBndLe a0 a1 a2 a3 m) caller.localOverhead),
        hDer.2.2.2.2.2.1,
        hDer.2.2.2.2.2.2.1,
        hDer.2.2.2.2.2.2.2.1,
        hDer.2.2.2.2.2.2.2.2.1,
        hDer.2.2.2.2.2.2.2.2.2.1,
        hDer.2.2.2.2.2.2.2.2.2.2.1,
        hDer.2.2.2.2.2.2.2.2.2.2.2⟩
termination_by dag => sizeOf dag
decreasing_by
  have hmem : kids[i]'h1 ∈ kids := List.getElem_mem h1
  have hlt : sizeOf (kids[i]'h1) < sizeOf kids := List.sizeOf_lt_of_mem hmem
  simp_wf; omega

/-- **Root Execution & Constant-Time Soundness of Any Valid Internal DAG Node
(`callDagValid_node_exec_and_ct_sound`):**
For ANY valid internal node `.node caller kids`, derives real child callees & observers `(ics, obss)`
such that the root's composed linked x86-64 image passes `validateRALinked`, embeds
`caller.callerPrefixBytes`, and satisfies BOTH:
1. Full `ExecRALinkedInclusive` + `LinkedPost` (`FinalMem`, ABI restoration, exact inclusive bound
   `≤ (.node caller kids).topBound`), AND
2. Full `ComposedLeakageEnv` + `composed_leakage_sound` constant-time trace equality! -/
theorem callDagValid_node_exec_and_ct_sound
    {store : CertStore} (caller : DagCallerModule) (kids : List CallDagCert)
    (hval : CallDagValid store (.node caller kids)) :
    ∃ (ics : List InclusiveCallee) (obss : List ObserverModel),
      ChildrenSatisfySlots caller.childSlots ics obss ∧
      X86_64RegAllocLinkedSem.validateRALinked caller.callerProg caller.callerPlan
        (ics.map InclusiveCallee.callee) (caller.imageChunksFor ics) = true ∧
      (caller.imageChunksFor ics).flatten.take caller.callerPrefixBytes.length =
        caller.callerPrefixBytes ∧
      (∀ (init : MemAbiInitState) (writable : List MemRange)
         (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc),
        init.rsp0.toNat % 16 = 8 →
        (CallDagCert.node caller kids).topStack ≤ stackLimit →
        StackMemDisjoint init.rsp0 stackLimit init.readable writable →
        caller.entryPre init writable →
        ∃ (outerSteps totalInsns nonCallInsns : Nat)
          (sites : List ExecutedCallSite) (post : RALinkedState),
          ExecRALinkedInclusive (caller.imageChunksFor ics).flatten ics init.readable writable havoc
            outerSteps totalInsns nonCallInsns sites
            (mkInitialRAState init stackLimit stackMem0) post ∧
          nonCallInsns = caller.localOverhead ∧
          totalInsns ≤ (CallDagCert.node caller kids).topBound
            init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
          LinkedPost caller.callerProg caller.callerPlan (ics.map InclusiveCallee.callee)
            init writable stackLimit post) ∧
      (∀ (readable writable : List MemRange)
         (init1 init2 : MemAbiInitState) (stk1 stk2 : Mem) (havoc1 havoc2 : RAHavoc)
         (stackLimit : Nat),
        init1.readable = readable → init2.readable = readable →
        caller.selfLeakage.pubEq init1 init2 →
        init1.rsp0.toNat % 16 = 8 →
        (CallDagCert.node caller kids).topStack ≤ stackLimit →
        StackMemDisjoint init1.rsp0 stackLimit readable writable →
        StackMemDisjoint init2.rsp0 stackLimit readable writable →
        caller.entryPre init1 writable → caller.entryPre init2 writable →
        let site := caller.ctSiteFor ics obss readable writable
        let siteObs := caller.siteObsFor ics obss
        site.Checked ∧
        Nonempty (ComposedLeakageEnv site siteObs) ∧
        ∃ (n1 n2 : Nat) (post1 post2 : RALinkedState) (tr1 tr2 : List CtLeakEvent),
          site.Run havoc1 n1 (mkInitialRAState init1 stackLimit stk1) post1 tr1 ∧
          site.Run havoc2 n2 (mkInitialRAState init2 stackLimit stk2) post2 tr2 ∧
          post1.halted = true ∧ post2.halted = true ∧
          n1 = n2 ∧ tr1 = tr2 ∧ siteObs.observeTrace tr1 = siteObs.observeTrace tr2) := by
  unfold CallDagValid at hval
  rcases hval with ⟨hlen, hkids⟩
  obtain ⟨ics, obss, hSat, _, hStkLe, _, _, hBndLe⟩ :=
    callDagValid_derives_children caller.childSlots kids hlen (fun i h1 h2 =>
      ⟨(hkids i h1 h2).1, callDagValid_derives_real_interface (kids[i]'h1) (hkids i h1 h2).2⟩)
  have hCode := caller.caller_code_bound ics obss hSat
  refine ⟨ics, obss, hSat, hCode.1, hCode.2.1, ?_, ?_⟩
  · intro init writable stackLimit stackMem0 havoc hAlign hStk hDisj hPre
    simp only [CallDagCert.topStack] at hStk
    have hStkChild : caller.localFrame +
        ics.foldr (fun c acc => Nat.max (8 + c.callee.contract.calleeStackBytes) acc) 0 ≤ stackLimit :=
      Nat.le_trans (Nat.add_le_add_left hStkLe caller.localFrame) hStk
    obtain ⟨os, tot, nc, sites, post, hex, hnc, htot, hlp⟩ :=
      caller.caller_inclusive_sound ics obss hSat init writable stackLimit stackMem0 havoc
        hAlign hStkChild hDisj hPre
    refine ⟨os, tot, nc, sites, post, hex, hnc, ?_, hlp⟩
    simp only [CallDagCert.topBound]
    exact Nat.le_trans htot
      (Nat.add_le_add_left (hBndLe init.rdi init.rsi init.rdx init.rcx init.mem0) caller.localOverhead)
  · intro readable writable init1 init2 stk1 stk2 hv1 hv2 stackLimit hr1 hr2 hpub hAlign hStk hD1 hD2 hP1 hP2
    simp only [CallDagCert.topStack] at hStk
    have hStkChild : caller.localFrame +
        ics.foldr (fun c acc => Nat.max (8 + c.callee.contract.calleeStackBytes) acc) 0 ≤ stackLimit :=
      Nat.le_trans (Nat.add_le_add_left hStkLe caller.localFrame) hStk
    exact caller.caller_ct_sound ics obss hSat readable writable init1 init2 stk1 stk2 hv1 hv2
      stackLimit hr1 hr2 hpub hAlign hStkChild hD1 hD2 hP1 hP2

/-- Lookup the sub-DAG at an arbitrary path `path : List Nat` in a `k`-level `CallDagCert`. -/
def CallDagCert.subDagAt : CallDagCert → List Nat → Option CallDagCert
  | d, []               => some d
  | .leaf _, _ :: _     => none
  | .node _ kids, idx :: rest =>
      match kids[idx]? with
      | none   => none
      | some c => CallDagCert.subDagAt c rest

/-- Replace the sub-DAG at an arbitrary path `path : List Nat` in a `k`-level `CallDagCert`
with `newSub`, leaving EVERY ancestor `DagCallerModule` and EVERY sibling untouched! -/
def CallDagCert.replaceAt : CallDagCert → List Nat → CallDagCert → CallDagCert
  | _, [], newSub                => newSub
  | .leaf cert, _ :: _, _        => .leaf cert
  | .node caller kids, idx :: rest, newSub =>
      .node caller (kids.mapIdx fun j c => if j == idx then CallDagCert.replaceAt c rest newSub else c)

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

private theorem foldr_add_mono {α : Type} (f : α → Nat) :
    ∀ (xs ys : List α), xs.length = ys.length →
      (∀ (i : Nat) (h1 : i < xs.length) (h2 : i < ys.length), f (xs[i]'h1) ≤ f (ys[i]'h2)) →
      xs.foldr (fun x acc => f x + acc) 0 ≤ ys.foldr (fun y acc => f y + acc) 0
  | [], [], _, _ => Nat.le_refl 0
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | x :: xs, y :: ys, hlen, hle => by
    simp only [List.foldr_cons]
    have h0 : f x ≤ f y := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
    have hrest := foldr_add_mono f xs ys (Nat.succ.inj hlen)
      (fun i h1 h2 => hle (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
    omega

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

private theorem proof_chain_zero_reproof_swap_core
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
  | idx :: rest, .node caller kids, oldSub, newSub, hval, hsub, hnewVal, href => by
      unfold CallDagValid at hval
      rcases hval with ⟨hlen, hkids⟩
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
        have hidxSlot : idx < caller.childSlots.length := hlen ▸ hidxLt
        have hOldChildVal : CallDagValid store oldChild := holdEq ▸ (hkids idx hidxLt hidxSlot).2
        have ⟨hNewChildVal, hNewChildRef⟩ :=
          proof_chain_zero_reproof_swap_core hext rest oldChild oldSub newSub hOldChildVal hsub hnewVal href
        let kids' := kids.mapIdx fun j c => if j == idx then CallDagCert.replaceAt c rest newSub else c
        have hlen' : kids'.length = kids.length := by simp [kids']
        have hkidsElem : ∀ (i : Nat) (hi : i < kids'.length),
            kids'[i]'hi = if i == idx then CallDagCert.replaceAt (kids[i]'(hlen' ▸ hi)) rest newSub
                          else (kids[i]'(hlen' ▸ hi)) := by
          intro i hi
          simp [kids']
        have hdagVal' : CallDagValid store' (.node caller kids') := by
          unfold CallDagValid
          refine ⟨hlen'.trans hlen, fun i h1 h2 => ?_⟩
          rw [hkidsElem i h1]
          by_cases heq : i = idx
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte]
            have hslotOld : DagMatchesSlot (caller.childSlots[i]'h2) oldChild :=
              holdEq ▸ (hkids i hidxLt h2).1
            rw [holdEq]
            exact ⟨dagMatchesSlot_of_refines hslotOld hNewChildRef, hNewChildVal⟩
          · have hne : (i == idx) = false := beq_eq_false_iff_ne.mpr heq
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            have h1' : i < kids.length := hlen' ▸ h1
            exact ⟨(hkids i h1' h2).1,
              callDagValid_under_store_extension hext (kids[i]'h1') (hkids i h1' h2).2⟩
        have hstackMono : (CallDagCert.node caller kids').topStack ≤ (CallDagCert.node caller kids).topStack := by
          simp only [CallDagCert.topStack]
          apply Nat.add_le_add_left
          apply foldr_max_mono CallDagCert.topStack kids' kids hlen'
          intro i h1 h2
          rw [hkidsElem i h1]
          by_cases heq : i = idx
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, holdEq]
            exact hNewChildRef.2.2.2.1
          · have hne : (i == idx) = false := beq_eq_false_iff_ne.mpr heq
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_refl _
        have hcodeMono : (CallDagCert.node caller kids').topCodeCap ≤ (CallDagCert.node caller kids).topCodeCap := by
          simp only [CallDagCert.topCodeCap]
          apply Nat.add_le_add_left
          apply foldr_add_mono CallDagCert.topCodeCap kids' kids hlen'
          intro i h1 h2
          rw [hkidsElem i h1]
          by_cases heq : i = idx
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, holdEq]
            exact hNewChildRef.2.2.2.2.1
          · have hne : (i == idx) = false := beq_eq_false_iff_ne.mpr heq
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_refl _
        have hboundMono : ∀ rdi rsi rdx rcx mem,
            (CallDagCert.node caller kids').topBound rdi rsi rdx rcx mem ≤
              (CallDagCert.node caller kids).topBound rdi rsi rdx rcx mem := by
          intro rdi rsi rdx rcx mem
          simp only [CallDagCert.topBound]
          apply Nat.add_le_add_left
          apply foldr_sum_mono (fun c => c.topBound rdi rsi rdx rcx mem) kids' kids hlen'
          intro i h1 h2
          rw [hkidsElem i h1]
          by_cases heq : i = idx
          · subst heq
            simp only [beq_self_eq_true, ↓reduceIte, holdEq]
            exact hNewChildRef.2.2.2.2.2.2.2 rdi rsi rdx rcx mem
          · have hne : (i == idx) = false := beq_eq_false_iff_ne.mpr heq
            simp only [hne, Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_refl _
        exact ⟨hdagVal', rfl, rfl, rfl, hstackMono, hcodeMono,
          leakagePolicyCompatible_refl caller.selfLeakage caller.selfLeakageArity,
          fun _ _ h => h, hboundMono⟩

/-- **THEOREM 4 (`proof_chain_zero_reproof_swap` — Real Code-Backed Zero-Reproof Arbitrary-Depth
Sub-Module Substitution):**
Given ANY valid `k`-level real code-backed call tree/DAG `dag` in `store`, ANY extended store
`store' ⊇ store`, ANY target path `path : List Nat` identifying ANY leaf OR intermediate sub-DAG
`oldSub`, and ANY replacement sub-DAG `newSub` valid in `store'` that satisfies `DagRefines newSub oldSub`
(same `targetOff`, `contractId`, `CalleeContract`, tighter or equal stack budget, equal or stronger
leakage policy, tighter or equal inclusive bound — with ARBITRARY different code size, instructions,
and register allocation!):

1. The swapped top-level DAG `dag.replaceAt path newSub` is IMMEDIATELY `CallDagValid store'`
   with **ZERO re-proof of the caller, parent, ancestor `DagCallerModule`s, or sibling modules**,
2. Its top-level exported `targetOff`, `contractId`, `CalleeContract`, `CalleeLeakageContract`,
   `topStack`, and `topBound` satisfy `DagRefines (dag.replaceAt path newSub) dag`,
3. It IMMEDIATELY derives a REAL machine-code root `InclusiveCallee` (`InclusiveCalleeInterface`,
   non-empty validated x86-64 bytes) and REAL instruction-derived `ObserverModel`
   (`CalleeLeakageContractHolds`) via `callDagValid_derives_real_interface`! -/
theorem proof_chain_zero_reproof_swap
    {store store' : CertStore}
    (hext : CertStore.Extends store store')
    (path : List Nat) (dag oldSub newSub : CallDagCert)
    (hval : CallDagValid store dag)
    (hsub : dag.subDagAt path = some oldSub)
    (hnewVal : CallDagValid store' newSub)
    (href : DagRefines newSub oldSub) :
    CallDagValid store' (dag.replaceAt path newSub) ∧
    DagRefines (dag.replaceAt path newSub) dag ∧
    (∃ (ic : InclusiveCallee) (obs : ObserverModel),
      DagRealInterface (dag.replaceAt path newSub) ic obs) := by
  have ⟨hVal', hRef'⟩ := proof_chain_zero_reproof_swap_core hext path dag oldSub newSub hval hsub hnewVal href
  exact ⟨hVal', hRef', callDagValid_derives_real_interface (dag.replaceAt path newSub) hVal'⟩

/-- **Root Execution & CT Corollary of `proof_chain_zero_reproof_swap`:**
Replacing ANY proper descendant at non-empty path `idx :: rest` inside ANY valid real code-backed
root caller `.node caller kids` immediately preserves the root's REAL `validateRALinked`,
`ExecRALinkedInclusive` (with tightened `topBound`), `LinkedPost` (`FinalMem` + ABI), and
`ComposedLeakageEnv` + `composed_leakage_sound` — with ZERO re-proof of `caller`, intermediate
ancestors, or siblings! -/
theorem proof_chain_zero_reproof_swap_node_exec_ct
    {store store' : CertStore}
    (hext : CertStore.Extends store store')
    (idx : Nat) (rest : List Nat) (caller : DagCallerModule) (kids : List CallDagCert)
    (oldSub newSub : CallDagCert)
    (hval : CallDagValid store (.node caller kids))
    (hsub : (CallDagCert.node caller kids).subDagAt (idx :: rest) = some oldSub)
    (hnewVal : CallDagValid store' newSub)
    (href : DagRefines newSub oldSub) :
    let kids' := kids.mapIdx fun j c => if j == idx then CallDagCert.replaceAt c rest newSub else c
    let swapped := CallDagCert.node caller kids'
    CallDagValid store' swapped ∧
    DagRefines swapped (.node caller kids) ∧
    (∃ (ic : InclusiveCallee) (obs : ObserverModel), DagRealInterface swapped ic obs) ∧
    (∃ (ics : List InclusiveCallee) (obss : List ObserverModel),
      ChildrenSatisfySlots caller.childSlots ics obss ∧
      X86_64RegAllocLinkedSem.validateRALinked caller.callerProg caller.callerPlan
        (ics.map InclusiveCallee.callee) (caller.imageChunksFor ics) = true ∧
      (caller.imageChunksFor ics).flatten.take caller.callerPrefixBytes.length =
        caller.callerPrefixBytes ∧
      (∀ (init : MemAbiInitState) (writable : List MemRange)
         (stackLimit : Nat) (stackMem0 : Mem) (havoc : RAHavoc),
        init.rsp0.toNat % 16 = 8 →
        swapped.topStack ≤ stackLimit →
        StackMemDisjoint init.rsp0 stackLimit init.readable writable →
        caller.entryPre init writable →
        ∃ (outerSteps totalInsns nonCallInsns : Nat)
          (sites : List ExecutedCallSite) (post : RALinkedState),
          ExecRALinkedInclusive (caller.imageChunksFor ics).flatten ics init.readable writable havoc
            outerSteps totalInsns nonCallInsns sites
            (mkInitialRAState init stackLimit stackMem0) post ∧
          nonCallInsns = caller.localOverhead ∧
          totalInsns ≤ swapped.topBound init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
          LinkedPost caller.callerProg caller.callerPlan (ics.map InclusiveCallee.callee)
            init writable stackLimit post) ∧
      (∀ (readable writable : List MemRange)
         (init1 init2 : MemAbiInitState) (stk1 stk2 : Mem) (havoc1 havoc2 : RAHavoc)
         (stackLimit : Nat),
        init1.readable = readable → init2.readable = readable →
        caller.selfLeakage.pubEq init1 init2 →
        init1.rsp0.toNat % 16 = 8 →
        swapped.topStack ≤ stackLimit →
        StackMemDisjoint init1.rsp0 stackLimit readable writable →
        StackMemDisjoint init2.rsp0 stackLimit readable writable →
        caller.entryPre init1 writable → caller.entryPre init2 writable →
        let site := caller.ctSiteFor ics obss readable writable
        let siteObs := caller.siteObsFor ics obss
        site.Checked ∧
        Nonempty (ComposedLeakageEnv site siteObs) ∧
        ∃ (n1 n2 : Nat) (post1 post2 : RALinkedState) (tr1 tr2 : List CtLeakEvent),
          site.Run havoc1 n1 (mkInitialRAState init1 stackLimit stk1) post1 tr1 ∧
          site.Run havoc2 n2 (mkInitialRAState init2 stackLimit stk2) post2 tr2 ∧
          post1.halted = true ∧ post2.halted = true ∧
          n1 = n2 ∧ tr1 = tr2 ∧ siteObs.observeTrace tr1 = siteObs.observeTrace tr2)) := by
  intro kids' swapped
  have ⟨hVal', hRef', hReal'⟩ :=
    proof_chain_zero_reproof_swap hext (idx :: rest) (.node caller kids) oldSub newSub
      hval hsub hnewVal href
  exact ⟨hVal', hRef', hReal', callDagValid_node_exec_and_ct_sound caller kids' hVal'⟩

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

/-- Concrete Stage 1 (`specPure → nssaCore`) for real `mem_fill`: connects frozen
`NoblePilot.MemFill.memFillSpec` (fill-byte agreement on `[dst, dst + len)` + preservation of
tail `[dst + len, dst + outSize)` and read-only guard `[ro, ro + roSize)`) + `@inv`/`@post`
NSSA VCGen (`NobleNssaVcGen.AllVCs`) to the NSSA source step bound `1 * len + 3`
(`NoblePilot.MemFill.memFillSourceBound len = len + 3`)! -/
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
    let len := (q.1 .rdx).toNat
    let fillByte : UInt8 := (q.1 .rcx &&& 0xff#64).toNat.toUInt8
    valid NoblePilot.MemFill.layout a = true ∧
    len ≤ q.2.2.2.1.size ∧
    len < 2 ^ 62 ∧
    CallMem a q.2.2.2.2.1 ∧
    q.2.2.2.2.2 = NoblePilot.MemFill.memFillSourceBound len ∧
    NobleNative.Refine.sourceMeasure NoblePilot.MemFill.source
      (q.1 .rdi) (q.1 .rsi) (q.1 .rdx) (q.1 .rcx) (memOf a) ≤ q.2.2.2.2.2 ∧
    NobleNssaVcGen.AllVCs
      (NobleNssaVcGen.vcGen a (NobleNssaVcGen.memFillAnnProg q.1 q.2.2.1.size)
        (NobleNssaVcGen.memFillPre q.1 (memOf a))
        (NobleNssaVcGen.memFillPost q.1 q.2.2.1.size)) ∧
    ∃ specHeap : Buf,
      NoblePilot.MemFill.memFillSpec a (q.1 .rdi) (q.1 .rsi)
        q.2.2.1.size q.2.2.2.1.size len fillByte specHeap
  Refines        := fun p q =>
    q.1 = p.1 ∧ q.2.1 = p.2.1 ∧ q.2.2.1 = p.2.2.1 ∧ q.2.2.2.1 = p.2.2.2.1 ∧ q.2.2.2.2.1 = p.2.2.2.2
  sound          := by
    intro ⟨regs, stk, ro, out0, mem0⟩ ⟨hv, hlen, hlen62, hcm⟩
    obtain ⟨_, u, _, _, _, _, _, _, _, _, hspec⟩ :=
      NoblePilot.MemFill.mem_fill_run (regs := regs) (stk := stk) (ro := ro) (out0 := out0) hv hlen
    have hvcs := NobleNssaVcGen.mem_fill_vcs_hold hv hlen (memOf (NoblePilot.MemFill.memFillCall regs stk ro out0))
    have hmeas := NoblePilot.MemFill.source_measure_bound
      (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx)
      (memOf (NoblePilot.MemFill.memFillCall regs stk ro out0))
    refine ⟨(regs, stk, ro, out0, mem0, NoblePilot.MemFill.memFillSourceBound (regs .rdx).toNat),
      ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨hv, hlen, hlen62, hcm, rfl, hmeas, hvcs, ⟨u.heap, hspec⟩⟩, ?_,
      memFramePreserved_refl mem0 _⟩
    simp [AffineStepBound.eval, NoblePilot.MemFill.memFillSourceBound]

/-- Concrete Stage 2 (`nssaCore → regionMachine`) for real `mem_fill` (47 bytes, exact translation-
validated bound `30 * S + 6` via `NoblePilot.MemFill.validated` + `NobleNative.Refine.validateBound_sound`,
carrying exact `NoblePilot.MemFill.memFillSpec` on `u.heap`). -/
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
    let len := (r.1 .rdx).toNat
    let fillByte : UInt8 := (r.1 .rcx &&& 0xff#64).toNat.toUInt8
    valid NoblePilot.MemFill.layout a = true ∧
    CallMem a r.2.2.2.2.1 ∧
    (∃ fuel, execRegionInsns NoblePilot.MemFill.layout a fuel (entry a) =
      some (r.2.2.2.2.2.1, r.2.2.2.2.2.2)) ∧
    r.2.2.2.2.2.1.r .rax = r.1 .rdx ∧
    NoblePilot.MemFill.memFillSpec a (r.1 .rdi) (r.1 .rsi)
      r.2.2.1.size r.2.2.2.1.size len fillByte r.2.2.2.2.2.1.heap
  Refines        := fun q r =>
    r.1 = q.1 ∧ r.2.1 = q.2.1 ∧ r.2.2.1 = q.2.2.1 ∧ r.2.2.2.1 = q.2.2.2.1 ∧ r.2.2.2.2.1 = q.2.2.2.2.1
  sound          := by
    intro ⟨regs, stk, ro, out0, mem0, S⟩ ⟨hv, hlen, _, hcm, hS, _, _, _⟩
    obtain ⟨_, u, insns, hexec, _, hinsns, _, _, hrax, _, hspec⟩ :=
      NoblePilot.MemFill.mem_fill_run (regs := regs) (stk := stk) (ro := ro) (out0 := out0) hv hlen
    refine ⟨(regs, stk, ro, out0, mem0, u, insns), ⟨rfl, rfl, rfl, rfl, rfl⟩,
      ⟨hv, hcm, ⟨_, hexec _ (Nat.le_refl _)⟩, hrax, hspec⟩, ?_, memFramePreserved_refl mem0 _⟩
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
with exact `1 * insns + 0` bound, exact caller-visible `FinalMem` (`unifiedToHeapMem`), AND exact
transported `memFillSpec` byte-level postcondition on `[dst, dst + len)` + preservation outside! -/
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
    let len := (s.1 .rdx).toNat
    let fillByte : UInt8 := (s.1 .rcx &&& 0xff#64).toNat.toUInt8
    let finalHeap := unifiedToHeapMem a.sp NoblePilot.MemFill.layout.frame s.2.2.2.2.1 s.2.2.2.2.2.1.base.mem
    ExecRALinkedStrictFlags bytes [] (regionsReadable a.regions) (regionsWritable a.regions)
      havoc s.2.2.2.2.2.2 st0 s.2.2.2.2.2.1 ∧
    ExecRALinked bytes [] (regionsReadable a.regions) (regionsWritable a.regions)
      havoc s.2.2.2.2.2.2 st0.base s.2.2.2.2.2.1.base ∧
    s.2.2.2.2.2.1.base.halted = true ∧
    s.2.2.2.2.2.1.base.regs .rax = s.1 .rdx ∧
    s.2.2.2.2.2.1.base.retPc = readMem64Le s.2.1 (s.1 .rsp) ∧
    (∀ i, i < len → finalHeap (s.1 .rsi + NobleNative.w i) = fillByte) ∧
    (∀ i b, len ≤ i → i < s.2.2.2.1.size →
      NobleNative.callerVisibleMem a a.heap0 (s.1 .rsi + NobleNative.w i) = some b →
      finalHeap (s.1 .rsi + NobleNative.w i) = b) ∧
    (∀ i b, i < s.2.2.1.size →
      NobleNative.callerVisibleMem a a.heap0 (s.1 .rdi + NobleNative.w i) = some b →
      finalHeap (s.1 .rdi + NobleNative.w i) = b) ∧
    (∃ specHeap : Buf,
      NoblePilot.MemFill.memFillSpec a (s.1 .rdi) (s.1 .rsi)
        s.2.2.1.size s.2.2.2.1.size len fillByte specHeap)
  Refines        := fun r s =>
    s.1 = r.1 ∧ s.2.1 = r.2.1 ∧ s.2.2.1 = r.2.2.1 ∧ s.2.2.2.1 = r.2.2.2.1 ∧
    s.2.2.2.2.1 = r.2.2.2.2.1 ∧ s.2.2.2.2.2.2 = r.2.2.2.2.2.2
  sound          := by
    intro ⟨regs, stk, ro, out0, mem0, u, insns⟩ ⟨hv, hcm, ⟨fuel, hex⟩, hrax, hspec⟩
    obtain ⟨_, stFin, htrS, htrB, _, hhalt, hregs, _, _, hretPc, _, hheap, hframe⟩ :=
      NobleRegionBridge.bridge_transfer (callees := []) (havoc := havoc)
        NobleRegionBridge.mem_fill_in_bridge_class.1 hv hcm (fun _ h => by cases h) hex
    refine ⟨(regs, stk, ro, out0, mem0, stFin, insns), ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ⟨htrS, htrB, hhalt, by rw [hregs]; exact hrax, hretPc,
       fun i hi => hheap _ _ (hspec.1 i hi),
       fun i b hge hi hcv => hheap _ _ ((hspec.2.1 i hge hi).trans hcv),
       fun i b hi hcv => hheap _ _ ((hspec.2.2 i hi).trans hcv),
       ⟨u.heap, hspec⟩⟩,
      by simp [AffineStepBound.id, AffineStepBound.eval], hframe⟩

/-- Concrete Stage 4 (`admittedX86 → admittedLinkedX86`) for real `mem_fill`: lifts `ExecRALinked`
into `ExecRALinkedInclusive` (`1 * insns + 0`, preserving exact `FinalMem` AND the full `memFillSpec`
fill-byte & preservation postcondition). -/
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
    let len := (s.1 .rdx).toNat
    let fillByte : UInt8 := (s.1 .rcx &&& 0xff#64).toNat.toUInt8
    let finalHeap := unifiedToHeapMem a.sp NoblePilot.MemFill.layout.frame s.2.2.2.2.1 s.2.2.2.2.2.1.base.mem
    ExecRALinkedStrictFlags bytes [] (regionsReadable a.regions) (regionsWritable a.regions)
      havoc s.2.2.2.2.2.2 st0 s.2.2.2.2.2.1 ∧
    ExecRALinkedInclusive bytes [] (regionsReadable a.regions) (regionsWritable a.regions)
      havoc s.2.2.2.2.2.2 s.2.2.2.2.2.2 s.2.2.2.2.2.2 [] st0.base s.2.2.2.2.2.1.base ∧
    s.2.2.2.2.2.1.base.halted = true ∧
    s.2.2.2.2.2.1.base.regs .rax = s.1 .rdx ∧
    s.2.2.2.2.2.1.base.retPc = readMem64Le s.2.1 (s.1 .rsp) ∧
    (∀ i, i < len → finalHeap (s.1 .rsi + NobleNative.w i) = fillByte) ∧
    (∀ i b, len ≤ i → i < s.2.2.2.1.size →
      NobleNative.callerVisibleMem a a.heap0 (s.1 .rsi + NobleNative.w i) = some b →
      finalHeap (s.1 .rsi + NobleNative.w i) = b) ∧
    (∀ i b, i < s.2.2.1.size →
      NobleNative.callerVisibleMem a a.heap0 (s.1 .rdi + NobleNative.w i) = some b →
      finalHeap (s.1 .rdi + NobleNative.w i) = b) ∧
    (∃ specHeap : Buf,
      NoblePilot.MemFill.memFillSpec a (s.1 .rdi) (s.1 .rsi)
        s.2.2.1.size s.2.2.2.1.size len fillByte specHeap)
  Refines        := fun s s' => s = s'
  sound          := fun s hpost => by
    obtain ⟨htrS, htrB, hhalt, hrax, hretPc, hfill, htail, hro, hspecEx⟩ := hpost
    exact ⟨s, rfl, ⟨htrS, execRALinked_to_inclusive_no_calls htrB, hhalt, hrax, hretPc,
        hfill, htail, hro, hspecEx⟩,
      by simp [AffineStepBound.id, AffineStepBound.eval],
      memFramePreserved_refl _ _⟩

/-- **Concrete 4-Stage Composed End-to-End `mem_fill` Certificate (`memFill4StageChainCert`):**
Constructed in O(1) via `proof_chain_vertical_4stage_compose` from:
  `Spec (memFillSpec) → NSSA (1*len+3) → RegionMachine (30*S+6) → AdmittedX86 (1*insns+0) → AdmittedLinkedX86 (1*insns+0)`
with exact composed affine bound `30 * (len + 3) + 6 = 30 * len + 96` AND full `memFillSpec`
fill-byte agreement + preservation carried end-to-end! -/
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

/-- **End-to-End `memFillSpec` Theorem for the 4-Stage Composed Vertical Chain:**
Directly from `(memFill4StageChainCert havoc).sound`, EVERY valid `mem_fill` call executes the
47-byte admitted x86-64 binary in BOTH `ExecRALinkedStrictFlags` AND `ExecRALinkedInclusive` within
`30 * (len + 3) + 6` instructions, satisfies exact `memFillSpec` (every byte in `[dst, dst + len)`
equals `fillByte`, every tail byte in `[dst + len, dst + outSize)` and read-only guard byte in
`[ro, ro + roSize)` is preserved), and preserves all memory outside `writable`! -/
theorem memFill4StageChain_preserves_memFillSpec
    (havoc : RAHavoc) {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf} {mem0 : Mem}
    (hv : valid NoblePilot.MemFill.layout (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    (hlen : (regs .rdx).toNat ≤ out0.size)
    (hlen62 : (regs .rdx).toNat < 2 ^ 62)
    (hcm : CallMem (NoblePilot.MemFill.memFillCall regs stk ro out0) mem0) :
    let a := NoblePilot.MemFill.memFillCall regs stk ro out0
    let bytes := imageBytes NoblePilot.MemFill.layout.image
    let st0 := mkBridgeEntryState NoblePilot.MemFill.layout a mem0
    let len := (regs .rdx).toNat
    let fillByte : UInt8 := (regs .rcx &&& 0xff#64).toNat.toUInt8
    ∃ (stFin : StrictRALinkedState) (insns : Nat),
      let finalHeap := unifiedToHeapMem a.sp NoblePilot.MemFill.layout.frame mem0 stFin.base.mem
      ExecRALinkedStrictFlags bytes [] (regionsReadable a.regions) (regionsWritable a.regions)
        havoc insns st0 stFin ∧
      ExecRALinkedInclusive bytes [] (regionsReadable a.regions) (regionsWritable a.regions)
        havoc insns insns insns [] st0.base stFin.base ∧
      insns ≤ 30 * (len + 3) + 6 ∧
      stFin.base.halted = true ∧
      stFin.base.regs .rax = regs .rdx ∧
      stFin.base.retPc = readMem64Le stk (regs .rsp) ∧
      (∀ i, i < len → finalHeap (regs .rsi + NobleNative.w i) = fillByte) ∧
      (∀ i b, len ≤ i → i < out0.size →
        NobleNative.callerVisibleMem a a.heap0 (regs .rsi + NobleNative.w i) = some b →
        finalHeap (regs .rsi + NobleNative.w i) = b) ∧
      (∀ i b, i < ro.size →
        NobleNative.callerVisibleMem a a.heap0 (regs .rdi + NobleNative.w i) = some b →
        finalHeap (regs .rdi + NobleNative.w i) = b) ∧
      memFramePreserved mem0 finalHeap (regionsWritable a.regions) ∧
      (∃ specHeap : Buf,
        NoblePilot.MemFill.memFillSpec a (regs .rdi) (regs .rsi) ro.size out0.size len fillByte specHeap) := by
  intro a bytes st0 len fillByte
  have hPre : (memFill4StageChainCert havoc).Pre (regs, stk, ro, out0, mem0) := ⟨hv, hlen, hlen62, hcm⟩
  obtain ⟨⟨r', s', ro', out', m', stFin, insns⟩, hRef, hPost, hCost, hFrame⟩ :=
    (memFill4StageChainCert havoc).sound (regs, stk, ro, out0, mem0) hPre
  dsimp only [memFill4StageChainCert, proof_chain_vertical_4stage_compose,
    proof_chain_vertical_compose, memFillStage1SpecToNssa, memFillStage2NssaToRegion,
    memFillStage3RegionToAdmitted, memFillStage4AdmittedToLinked] at hRef hPost hFrame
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
  have hEqS : s' = stk := hr3s.trans (hr2s.trans hr1s)
  have hEqRo : ro' = ro := hr3ro.trans (hr2ro.trans hr1ro)
  have hEqOut : out' = out0 := hr3out.trans (hr2out.trans hr1out)
  have hEqM : m' = mem0 := hr3m.trans (hr2m.trans hr1m)
  subst hEqR; subst hEqS; subst hEqRo; subst hEqOut; subst hEqM
  obtain ⟨htrS, htrInc, hhalt, hrax, hretPc, hfill, htail, hro, hspecEx⟩ := hPost
  have hInsLe : insns ≤ 30 * (len + 3) + 6 := by
    have hb := memFill4StageChain_exact_bound havoc len
    exact Nat.le_trans hCost (Nat.le_of_eq hb)
  exact ⟨stFin, insns, htrS, htrInc, hInsLe, hhalt, hrax, hretPc, hfill, htail, hro, hFrame, hspecEx⟩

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
    codeBytesCap     := 65536
    leakagePolicy    := outerCksumCalleeLeakContract
  }
  witness := {
    callee           := rfc1071InclusiveCallee targetOff
    observer         := rfc1071InstrDerivedObserver
    contractIdEq     := rfl
    stackLe          := Nat.le_refl 0
    codeLenLe        := by
      change X86_64CksumSem.rfc1071CksumBytes.length ≤ 65536
      decide +kernel
    codeCapLt        := show 65536 < 2 ^ 30 by decide
    codeNonEmpty     := by
      intro h; have hlen : X86_64CksumSem.rfc1071CksumBytes.length = 0 := congrArg List.length h
      have hpos : 0 < X86_64CksumSem.rfc1071CksumBytes.length := by decide +kernel
      omega
    boundPointwiseLe := fun _ _ _ _ _ => Nat.le_refl _
    boundMemIndep    := fun _ _ _ _ _ _ => rfl
    inclusiveSound   := rfc1071_inclusive_interface targetOff
    obsFullPc        := rfl
    obsFullBr        := rfl
    obsFullMem       := rfl
    obsFullCall      := rfl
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
    codeBytesCap     := 65664
    leakagePolicy    := outerCksumCalleeLeakContract
  }
  witness := {
    callee           := midCksumInclusiveCallee 128
    observer         := outerCksumInstrDerivedObserver
    contractIdEq     := rfl
    stackLe          := by
      show (midCksumInclusiveCallee 128).callee.contract.calleeStackBytes ≤ 16
      exact Nat.le_refl 16
    codeLenLe        := by
      change X86_64InclusiveAccounting.midCksumImageChunks.flatten.length ≤ 65664
      decide +kernel
    codeCapLt        := show 65664 < 2 ^ 30 by decide
    codeNonEmpty     := by
      intro h
      have hlen : X86_64InclusiveAccounting.midCksumImageChunks.flatten.length = 0 := congrArg List.length h
      have hpos : 0 < X86_64InclusiveAccounting.midCksumImageChunks.flatten.length := by decide +kernel
      omega
    boundPointwiseLe := fun _ _ _ _ _ => Nat.le_refl _
    boundMemIndep    := fun _ _ _ _ _ _ => rfl
    inclusiveSound   := midCksum_inclusive_interface 128
    obsFullPc        := rfl
    obsFullBr        := rfl
    obsFullMem       := rfl
    obsFullCall      := rfl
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
    codeBytesCap     := 65536
    leakagePolicy    := clCalleeLeakContract
  }
  witness := {
    callee           := clInclusiveCallee
    observer         := clInstrDerivedObserver
    contractIdEq     := rfl
    stackLe          := Nat.le_refl 0
    codeLenLe        := by
      change clCalleeBytes.length ≤ 65536
      decide +kernel
    codeCapLt        := show 65536 < 2 ^ 30 by decide
    codeNonEmpty     := by
      intro h; have hlen : clCalleeBytes.length = 0 := congrArg List.length h
      have hpos : 0 < clCalleeBytes.length := by decide +kernel
      omega
    boundPointwiseLe := fun _ _ _ _ _ => Nat.le_refl _
    boundMemIndep    := fun _ _ _ _ _ _ => rfl
    inclusiveSound   := cl_inclusive_interface
    obsFullPc        := rfl
    obsFullBr        := rfl
    obsFullMem       := rfl
    obsFullCall      := rfl
    leakageSound     := clInstrDerivedObserver_holds
  }

/-- Honest secret-memory constant-time leakage contract for the byte-class scanner family
(`k1Base`, `k1Fast`, `k1Avx2`): pointer/length arguments (`rdi, rsi, rdx`) are `Public` while the
scanned buffer contents `mem0` are `Secret` (only `readable` region map is public)! Every single
decoded instruction in `k1Base` (101 B), `k1Fast` (69 B), and `k1Avx2` (231 B) is proved
secret-memory constant-time directly under `k1ScannerInstrDerivedObserver`! -/
def byteClassScannerLeakContract : CalleeLeakageContract where
  observerModelName := fullCtObserverName
  arity             := 3
  paramSecrecy      := fun _ => .Public
  retSecrecy        := .Secret
  outMemSecrecy     := .Secret
  permittedDeclass  := DeclassificationPolicy.none
  extraPubMemEq     := fun s1 s2 => s1.readable = s2.readable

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

-- Factored dispatch helper so `nanoda_bin` never WHNF-reduces `decodeAvx2Program` inline.
private def k1ScannerTraceOfDecode
    (targetOff fuel : Nat) (retAddr : BitVec 64)
    (abiInit : MemAbiInitState)
    (memDec : Option (List X86_64MemSem.DecodedMemInstr))
    (avxDec : Option (List X86_64Avx2Sem.DecodedAvx2Instr)) : List CtLeakEvent :=
  match memDec with
  | some prog =>
      let st0 := X86_64MemSem.initMemStateFromAbi [(abiInit.rsi, 8#64)]
        { abiInit with readable := [(abiInit.rdi, abiInit.rdx)] }
      execK1MemLoopLogged targetOff fuel prog 0 retAddr st0
  | none =>
      match avxDec with
      | some prog =>
          let st0 := X86_64Avx2Sem.initAvx2StateFromAbi [(abiInit.rsi, 8#64)]
            { base := { abiInit with readable := [(abiInit.rdi, abiInit.rdx)] },
              ymmInit := fun _ => 0#256, zmmHiInit := fun _ => 0#256, kInit := fun _ => 0#64 }
          execK1Avx2LoopLogged targetOff fuel prog 0 retAddr st0
      | none => []

private theorem k1ScannerTraceOfDecode_avx2
    (targetOff fuel : Nat) (retAddr : BitVec 64) (abiInit : MemAbiInitState)
    (memDec : Option (List X86_64MemSem.DecodedMemInstr))
    (avxDec : Option (List X86_64Avx2Sem.DecodedAvx2Instr))
    (prog : List X86_64Avx2Sem.DecodedAvx2Instr)
    (hmem : memDec = none) (havx : avxDec = some prog) :
    k1ScannerTraceOfDecode targetOff fuel retAddr abiInit memDec avxDec =
      execK1Avx2LoopLogged targetOff fuel prog 0 retAddr
        (X86_64Avx2Sem.initAvx2StateFromAbi [(abiInit.rsi, 8#64)]
          { base := { abiInit with readable := [(abiInit.rdi, abiInit.rdx)] },
            ymmInit := fun _ => 0#256, zmmHiInit := fun _ => 0#256, kInit := fun _ => 0#64 }) := by
  subst hmem; subst havx; rfl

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
    k1ScannerTraceOfDecode lc.targetOff fuel cInit.retAddr abiInit
      (X86_64MemSem.decodeProgram lc.calleeBytes)
      (X86_64Avx2Sem.decodeAvx2Program lc.calleeBytes)

private def isK1MemPubReg (r : X86_64MemSem.Reg) : Bool :=
  match r with
  | .rdi | .rsi | .rdx | .rsp => true
  | _ => false

private def k1MemEaPub (ea : X86_64MemSem.MemAddr) : Bool :=
  (match ea.base with | none => true | some r => isK1MemPubReg r) &&
  (match ea.index with | none => true | some (r, _) => isK1MemPubReg r)

private def isK1MemReg8Pub (r : X86_64MemSem.Reg8) : Bool :=
  match r with
  | .lo reg | .hi reg => isK1MemPubReg reg

private def k1LookupMode (m : List (Nat × Nat)) (pc : Nat) : Nat :=
  match m.find? (fun p => p.1 == pc) with
  | some (_, v) => v
  | none => 0

private def k1MemModeLe (need haveM : Nat) : Bool :=
  match need with
  | 0 => true
  | 1 => haveM == 1
  | 2 => haveM == 2
  | 3 => haveM == 3 || haveM == 4
  | _ => haveM == 4

private def checkK1MemInstrCt (modes : List (Nat × Nat)) (d : X86_64MemSem.DecodedMemInstr) : Bool :=
  let mIn := k1LookupMode modes d.offset
  let mOut := k1LookupMode modes d.nextPc
  match d.instr with
  | .ret => true
  | .jmp tgt => k1MemModeLe (k1LookupMode modes tgt) mIn
  | .jcc .le tgt =>
      k1MemModeLe 4 mIn && k1MemModeLe (k1LookupMode modes tgt) mIn && k1MemModeLe mOut mIn
  | .jcc .ne tgt =>
      k1MemModeLe 3 mIn && k1MemModeLe (k1LookupMode modes tgt) mIn && k1MemModeLe mOut mIn
  | .testRR .w64 lhs rhs =>
      isK1MemPubReg lhs && isK1MemPubReg rhs && k1MemModeLe mOut 4
  | .inc .w64 dst =>
      isK1MemPubReg dst && k1MemModeLe mOut 3
  | .dec .w64 dst =>
      isK1MemPubReg dst && k1MemModeLe mOut 3
  | .push _ => k1MemModeLe mOut mIn
  | .pop dst => !isK1MemPubReg dst && k1MemModeLe mOut mIn
  | .nop => k1MemModeLe mOut mIn
  | .movImm _ dst _ => !isK1MemPubReg dst && k1MemModeLe mOut mIn
  | .movRR _ dst _ => !isK1MemPubReg dst && k1MemModeLe mOut mIn
  | .movzx8 dst _ => !isK1MemPubReg dst && k1MemModeLe mOut mIn
  | .loadZx8 dst ea => !isK1MemPubReg dst && k1MemEaPub ea && k1MemModeLe mOut mIn
  | .store .w64 ea _ => k1MemEaPub ea && k1MemModeLe mOut mIn
  | .aluRR _ .xor dst src => !isK1MemPubReg dst && (dst == src) && k1MemModeLe mOut 0
  | .aluRR _ .and dst _ => !isK1MemPubReg dst && k1MemModeLe mOut 0
  | .aluRR _ .add dst _ => !isK1MemPubReg dst && k1MemModeLe mOut 0
  | .alu8RR .or dst _ => !isK1MemReg8Pub dst && k1MemModeLe mOut 0
  | .alu8RI .and dst _ => !isK1MemReg8Pub dst && k1MemModeLe mOut 0
  | .alu8RI .cmp _ _ => k1MemModeLe mOut 1 || k1MemModeLe mOut 2
  | .shift .w64 .shr dst _ => !isK1MemPubReg dst && k1MemModeLe mOut 0
  | .setcc .e dst => !isK1MemReg8Pub dst && k1MemModeLe 1 mIn && k1MemModeLe mOut mIn
  | .setcc .b dst => !isK1MemReg8Pub dst && k1MemModeLe 2 mIn && k1MemModeLe mOut mIn
  | _ => false

private def checkK1MemProgCt (prog : List X86_64MemSem.DecodedMemInstr) (modes : List (Nat × Nat)) : Bool :=
  prog.all (checkK1MemInstrCt modes)

private def K1MemCtRel (mode : Nat) (s1 s2 : X86_64MemSem.MemState) : Prop :=
  s1.rdi = s2.rdi ∧ s1.rsi = s2.rsi ∧ s1.rdx = s2.rdx ∧ s1.rsp = s2.rsp ∧
  s1.rspDirty = s2.rspDirty ∧ s1.stackAlloc = s2.stackAlloc ∧ s1.stack = s2.stack ∧
  s1.readable = s2.readable ∧ s1.writable = s2.writable ∧
  (mode = 1 → s1.flags.zf.isSome = true ∧ s2.flags.zf.isSome = true) ∧
  (mode = 2 → s1.flags.cf.isSome = true ∧ s2.flags.cf.isSome = true) ∧
  (mode = 3 → s1.flags.zf = s2.flags.zf) ∧
  (mode = 4 → s1.flags = s2.flags)

private theorem k1Mem_pubReg_eq {mode : Nat} {s1 s2 : X86_64MemSem.MemState}
    (hrel : K1MemCtRel mode s1 s2) {r : X86_64MemSem.Reg} (hr : isK1MemPubReg r = true) :
    X86_64MemSem.getReg64 s1 r = X86_64MemSem.getReg64 s2 r := by
  cases r <;> simp [isK1MemPubReg] at hr <;>
    simp [X86_64MemSem.getReg64, hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1]

private theorem k1Mem_ea_eq {mode : Nat} {s1 s2 : X86_64MemSem.MemState}
    (hrel : K1MemCtRel mode s1 s2) {ea : X86_64MemSem.MemAddr} (hea : k1MemEaPub ea = true) :
    X86_64MemSem.evalMemAddr s1 ea = X86_64MemSem.evalMemAddr s2 ea := by
  simp only [k1MemEaPub, Bool.and_eq_true] at hea
  rcases ea with ⟨base, idx, disp⟩
  cases base with
  | none =>
    cases idx with
    | none => rfl
    | some p =>
      have hp := k1Mem_pubReg_eq hrel hea.2
      simp only [X86_64MemSem.evalMemAddr, hp]
  | some rb =>
    have hb := k1Mem_pubReg_eq hrel hea.1
    cases idx with
    | none => simp only [X86_64MemSem.evalMemAddr, hb]
    | some p =>
      have hp := k1Mem_pubReg_eq hrel hea.2
      simp only [X86_64MemSem.evalMemAddr, hb, hp]

private theorem k1Mem_setReg64_secret {s : X86_64MemSem.MemState} {r : X86_64MemSem.Reg}
    (hsec : isK1MemPubReg r = false) (v : BitVec 64) :
    let s' := X86_64MemSem.setReg64 s r v
    s'.rdi = s.rdi ∧ s'.rsi = s.rsi ∧ s'.rdx = s.rdx ∧ s'.rsp = s.rsp ∧
    s'.rspDirty = s.rspDirty ∧ s'.stackAlloc = s.stackAlloc ∧ s'.stack = s.stack ∧
    s'.readable = s.readable ∧ s'.writable = s.writable ∧ s'.flags = s.flags := by
  cases r <;> simp [isK1MemPubReg] at hsec <;> simp [X86_64MemSem.setReg64]

private theorem k1Mem_setReg32_secret {s : X86_64MemSem.MemState} {r : X86_64MemSem.Reg}
    (hsec : isK1MemPubReg r = false) (v : BitVec 32) :
    let s' := X86_64MemSem.setReg32 s r v
    s'.rdi = s.rdi ∧ s'.rsi = s.rsi ∧ s'.rdx = s.rdx ∧ s'.rsp = s.rsp ∧
    s'.rspDirty = s.rspDirty ∧ s'.stackAlloc = s.stackAlloc ∧ s'.stack = s.stack ∧
    s'.readable = s.readable ∧ s'.writable = s.writable ∧ s'.flags = s.flags := by
  exact k1Mem_setReg64_secret hsec (BitVec.zeroExtend 64 v)

private theorem k1Mem_setReg8_secret {s : X86_64MemSem.MemState} {r : X86_64MemSem.Reg8}
    (hsec : isK1MemReg8Pub r = false) (v : BitVec 8) :
    let s' := X86_64MemSem.setReg8 s r v
    s'.rdi = s.rdi ∧ s'.rsi = s.rsi ∧ s'.rdx = s.rdx ∧ s'.rsp = s.rsp ∧
    s'.rspDirty = s.rspDirty ∧ s'.stackAlloc = s.stackAlloc ∧ s'.stack = s.stack ∧
    s'.readable = s.readable ∧ s'.writable = s.writable ∧ s'.flags = s.flags := by
  cases r with
  | lo reg => exact k1Mem_setReg64_secret hsec _
  | hi reg => exact k1Mem_setReg64_secret hsec _

private theorem k1Mem_mode_weaken {m1 m2 : Nat} {s1 s2 : X86_64MemSem.MemState}
    (hle : k1MemModeLe m2 m1 = true) (hrel : K1MemCtRel m1 s1 s2) :
    K1MemCtRel m2 s1 s2 := by
  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2.1,
    hrel.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.1, hrel.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro hm; subst hm; simp only [k1MemModeLe, beq_iff_eq] at hle; subst hle
    exact hrel.2.2.2.2.2.2.2.2.2.1 rfl
  · intro hm; subst hm; simp only [k1MemModeLe, beq_iff_eq] at hle; subst hle
    exact hrel.2.2.2.2.2.2.2.2.2.2.1 rfl
  · intro hm; subst hm; simp only [k1MemModeLe, Bool.or_eq_true, beq_iff_eq] at hle
    rcases hle with rfl | rfl
    · exact hrel.2.2.2.2.2.2.2.2.2.2.2.1 rfl
    · exact congrArg X86_64MemSem.Flags.zf (hrel.2.2.2.2.2.2.2.2.2.2.2.2 rfl)
  · intro hm; subst hm; simp only [k1MemModeLe, beq_iff_eq] at hle; subst hle
    exact hrel.2.2.2.2.2.2.2.2.2.2.2.2 rfl

private theorem findInstr_mem_prog {prog : List X86_64MemSem.DecodedMemInstr} {pc : Nat}
    {d : X86_64MemSem.DecodedMemInstr} (h : X86_64MemSem.findInstr prog pc = some d) :
    d ∈ prog := by
  induction prog with
  | nil => cases h
  | cons hd tl ih =>
    unfold X86_64MemSem.findInstr at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

private theorem findInstr_offset_eq {prog : List X86_64MemSem.DecodedMemInstr} {pc : Nat}
    {d : X86_64MemSem.DecodedMemInstr} (h : X86_64MemSem.findInstr prog pc = some d) :
    d.offset = pc := by
  induction prog with
  | nil => cases h
  | cons hd tl ih =>
    unfold X86_64MemSem.findInstr at h
    split at h
    · rename_i heq; cases h; exact beq_iff_eq.mp heq
    · exact ih h

private theorem k1Mem_step_ct {modes : List (Nat × Nat)} {d : X86_64MemSem.DecodedMemInstr}
    {s1 s2 : X86_64MemSem.MemState}
    (hchk : checkK1MemInstrCt modes d = true)
    (hrel : K1MemCtRel (k1LookupMode modes d.offset) s1 s2)
    (hnotCtl : (∀ cc tgt, d.instr ≠ .jcc cc tgt) ∧ (∀ tgt, d.instr ≠ .jmp tgt) ∧ d.instr ≠ .ret) :
    (∀ baseOff, k1MemInstLeakEvents baseOff d s1 = k1MemInstLeakEvents baseOff d s2) ∧
    match X86_64MemSem.execMemInstr s1 d.instr, X86_64MemSem.execMemInstr s2 d.instr with
    | none, none => True
    | some t1, some t2 => K1MemCtRel (k1LookupMode modes d.nextPc) t1 t2
    | _, _ => False := by
  have hbase := hrel
  rcases hrel with ⟨hrdi, hrsi, hrdx, hrsp, hdirty, halloc, hstk, hread, hwrite, hzfD, hcfD, hzfEq, hflEq⟩
  cases hi : d.instr with
  | ret => exact absurd hi hnotCtl.2.2
  | jmp tgt => exact absurd hi (hnotCtl.2.1 tgt)
  | jcc cc tgt => exact absurd hi (hnotCtl.1 cc tgt)
  | nop =>
    simp only [checkK1MemInstrCt, hi] at hchk
    refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
    simpa [X86_64MemSem.execMemInstr] using k1Mem_mode_weaken hchk hbase
  | push src =>
    simp only [checkK1MemInstrCt, hi] at hchk
    refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi, X86_64MemSem.getReg64, hrsp], ?_⟩
    simp only [X86_64MemSem.execMemInstr, hdirty, halloc, hstk]
    cases s2.rspDirty <;> cases s2.stackAlloc <;> cases Nat.ble 64 s2.stack.length <;> try exact trivial
    apply k1Mem_mode_weaken hchk
    exact ⟨hrdi, hrsi, hrdx, by simp [hrsp], rfl, rfl, rfl, hread, hwrite,
      hzfD, hcfD, hzfEq, hflEq⟩
  | pop dst =>
    simp only [checkK1MemInstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi, X86_64MemSem.getReg64, hrsp], ?_⟩
    simp only [X86_64MemSem.execMemInstr, hdirty, halloc, hstk]
    cases s2.rspDirty <;> cases s2.stackAlloc <;> cases hst2 : s2.stack <;> try exact trivial
    rename_i hd2 tl2
    have hs1 := k1Mem_setReg64_secret
      (s := { s1 with rsp := s1.rsp + 8#64, stackAlloc := 0, stack := tl2, rspDirty := false }) hchk.1
      (NobleMemSem.readU64 s1.stackMem s1.rsp)
    have hs2 := k1Mem_setReg64_secret
      (s := { s2 with rsp := s2.rsp + 8#64, stackAlloc := 0, stack := tl2, rspDirty := false }) hchk.1
      (NobleMemSem.readU64 s2.stackMem s2.rsp)
    apply k1Mem_mode_weaken hchk.2
    refine ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
      by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; simp [hrsp],
      by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1],
      by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1],
      by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1],
      by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
      by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
      (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfD h),
      (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hcfD h),
      (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfEq h),
      (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hflEq h)⟩
  | testRR w lhs rhs =>
    cases w with
    | w32 => simp [checkK1MemInstrCt, hi] at hchk
    | w64 =>
      simp only [checkK1MemInstrCt, hi, Bool.and_eq_true] at hchk
      have hl := k1Mem_pubReg_eq hbase hchk.1.1
      have hr := k1Mem_pubReg_eq hbase hchk.1.2
      refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
      simp only [X86_64MemSem.execMemInstr]
      apply k1Mem_mode_weaken hchk.2
      refine ⟨hrdi, hrsi, hrdx, hrsp, hdirty, halloc, hstk, hread, hwrite,
        (fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
        (fun _ => by rw [hl, hr])⟩
  | inc w dst =>
    cases w with
    | w32 => simp [checkK1MemInstrCt, hi] at hchk
    | w64 =>
      simp only [checkK1MemInstrCt, hi, Bool.and_eq_true] at hchk
      have hd := k1Mem_pubReg_eq hbase hchk.1
      refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
      simp only [X86_64MemSem.execMemInstr]
      apply k1Mem_mode_weaken hchk.2
      have hset : ∀ r, isK1MemPubReg r = true →
          X86_64MemSem.getReg64 (X86_64MemSem.setReg64 s1 dst (X86_64MemSem.getReg64 s1 dst + 1#64)) r =
          X86_64MemSem.getReg64 (X86_64MemSem.setReg64 s2 dst (X86_64MemSem.getReg64 s2 dst + 1#64)) r := by
        intro r hpr
        cases dst <;> simp [isK1MemPubReg] at hchk <;> cases r <;> simp [isK1MemPubReg] at hpr <;>
          simp [X86_64MemSem.setReg64, X86_64MemSem.getReg64, hrdi, hrsi, hrdx, hrsp]
      have hds : (X86_64MemSem.setReg64 s1 dst (X86_64MemSem.getReg64 s1 dst + 1#64)).rspDirty =
                 (X86_64MemSem.setReg64 s2 dst (X86_64MemSem.getReg64 s2 dst + 1#64)).rspDirty := by
        cases dst <;> simp [isK1MemPubReg] at hchk <;> simp [X86_64MemSem.setReg64, hdirty]
      have hsa : (X86_64MemSem.setReg64 s1 dst (X86_64MemSem.getReg64 s1 dst + 1#64)).stackAlloc =
                 (X86_64MemSem.setReg64 s2 dst (X86_64MemSem.getReg64 s2 dst + 1#64)).stackAlloc := by
        cases dst <;> simp [isK1MemPubReg] at hchk <;> simp [X86_64MemSem.setReg64, halloc]
      have hst : (X86_64MemSem.setReg64 s1 dst (X86_64MemSem.getReg64 s1 dst + 1#64)).stack =
                 (X86_64MemSem.setReg64 s2 dst (X86_64MemSem.getReg64 s2 dst + 1#64)).stack := by
        cases dst <;> simp [isK1MemPubReg] at hchk <;> simp [X86_64MemSem.setReg64, hstk]
      have hrd : (X86_64MemSem.setReg64 s1 dst (X86_64MemSem.getReg64 s1 dst + 1#64)).readable =
                 (X86_64MemSem.setReg64 s2 dst (X86_64MemSem.getReg64 s2 dst + 1#64)).readable := by
        cases dst <;> simp [isK1MemPubReg] at hchk <;> simp [X86_64MemSem.setReg64, hread]
      have hwr : (X86_64MemSem.setReg64 s1 dst (X86_64MemSem.getReg64 s1 dst + 1#64)).writable =
                 (X86_64MemSem.setReg64 s2 dst (X86_64MemSem.getReg64 s2 dst + 1#64)).writable := by
        cases dst <;> simp [isK1MemPubReg] at hchk <;> simp [X86_64MemSem.setReg64, hwrite]
      refine ⟨hset .rdi rfl, hset .rsi rfl, hset .rdx rfl, hset .rsp rfl,
        hds, hsa, hst, hrd, hwr,
        (fun h => by cases h), (fun h => by cases h),
        (fun _ => by dsimp only; rw [hd]), (fun h => by cases h)⟩
  | dec w dst =>
    cases w with
    | w32 => simp [checkK1MemInstrCt, hi] at hchk
    | w64 =>
      simp only [checkK1MemInstrCt, hi, Bool.and_eq_true] at hchk
      have hd := k1Mem_pubReg_eq hbase hchk.1
      refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
      simp only [X86_64MemSem.execMemInstr]
      apply k1Mem_mode_weaken hchk.2
      have hset : ∀ r, isK1MemPubReg r = true →
          X86_64MemSem.getReg64 (X86_64MemSem.setReg64 s1 dst (X86_64MemSem.getReg64 s1 dst - 1#64)) r =
          X86_64MemSem.getReg64 (X86_64MemSem.setReg64 s2 dst (X86_64MemSem.getReg64 s2 dst - 1#64)) r := by
        intro r hpr
        cases dst <;> simp [isK1MemPubReg] at hchk <;> cases r <;> simp [isK1MemPubReg] at hpr <;>
          simp [X86_64MemSem.setReg64, X86_64MemSem.getReg64, hrdi, hrsi, hrdx, hrsp]
      have hds : (X86_64MemSem.setReg64 s1 dst (X86_64MemSem.getReg64 s1 dst - 1#64)).rspDirty =
                 (X86_64MemSem.setReg64 s2 dst (X86_64MemSem.getReg64 s2 dst - 1#64)).rspDirty := by
        cases dst <;> simp [isK1MemPubReg] at hchk <;> simp [X86_64MemSem.setReg64, hdirty]
      have hsa : (X86_64MemSem.setReg64 s1 dst (X86_64MemSem.getReg64 s1 dst - 1#64)).stackAlloc =
                 (X86_64MemSem.setReg64 s2 dst (X86_64MemSem.getReg64 s2 dst - 1#64)).stackAlloc := by
        cases dst <;> simp [isK1MemPubReg] at hchk <;> simp [X86_64MemSem.setReg64, halloc]
      have hst : (X86_64MemSem.setReg64 s1 dst (X86_64MemSem.getReg64 s1 dst - 1#64)).stack =
                 (X86_64MemSem.setReg64 s2 dst (X86_64MemSem.getReg64 s2 dst - 1#64)).stack := by
        cases dst <;> simp [isK1MemPubReg] at hchk <;> simp [X86_64MemSem.setReg64, hstk]
      have hrd : (X86_64MemSem.setReg64 s1 dst (X86_64MemSem.getReg64 s1 dst - 1#64)).readable =
                 (X86_64MemSem.setReg64 s2 dst (X86_64MemSem.getReg64 s2 dst - 1#64)).readable := by
        cases dst <;> simp [isK1MemPubReg] at hchk <;> simp [X86_64MemSem.setReg64, hread]
      have hwr : (X86_64MemSem.setReg64 s1 dst (X86_64MemSem.getReg64 s1 dst - 1#64)).writable =
                 (X86_64MemSem.setReg64 s2 dst (X86_64MemSem.getReg64 s2 dst - 1#64)).writable := by
        cases dst <;> simp [isK1MemPubReg] at hchk <;> simp [X86_64MemSem.setReg64, hwrite]
      refine ⟨hset .rdi rfl, hset .rsi rfl, hset .rdx rfl, hset .rsp rfl,
        hds, hsa, hst, hrd, hwr,
        (fun h => by cases h), (fun h => by cases h),
        (fun _ => by dsimp only; rw [hd]), (fun h => by cases h)⟩
  | movImm w dst imm =>
    simp only [checkK1MemInstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
    cases w with
    | w64 =>
      have hs1 := k1Mem_setReg64_secret (s := s1) hchk.1 imm
      have hs2 := k1Mem_setReg64_secret (s := s2) hchk.1 imm
      apply k1Mem_mode_weaken hchk.2
      exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
        by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
        by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
        by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
        by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
        by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
        by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfD h),
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hcfD h),
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfEq h),
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hflEq h)⟩
    | w32 =>
      have hs1 := k1Mem_setReg32_secret (s := s1) hchk.1 (BitVec.extractLsb' 0 32 imm)
      have hs2 := k1Mem_setReg32_secret (s := s2) hchk.1 (BitVec.extractLsb' 0 32 imm)
      apply k1Mem_mode_weaken hchk.2
      exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
        by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
        by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
        by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
        by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
        by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
        by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfD h),
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hcfD h),
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfEq h),
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hflEq h)⟩
  | movRR w dst src =>
    simp only [checkK1MemInstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
    cases w with
    | w64 =>
      have hs1 := k1Mem_setReg64_secret (s := s1) hchk.1 (X86_64MemSem.getReg64 s1 src)
      have hs2 := k1Mem_setReg64_secret (s := s2) hchk.1 (X86_64MemSem.getReg64 s2 src)
      apply k1Mem_mode_weaken hchk.2
      exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
        by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
        by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
        by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
        by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
        by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
        by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfD h),
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hcfD h),
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfEq h),
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hflEq h)⟩
    | w32 =>
      have hs1 := k1Mem_setReg32_secret (s := s1) hchk.1 (X86_64MemSem.getReg32 s1 src)
      have hs2 := k1Mem_setReg32_secret (s := s2) hchk.1 (X86_64MemSem.getReg32 s2 src)
      apply k1Mem_mode_weaken hchk.2
      exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
        by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
        by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
        by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
        by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
        by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
        by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfD h),
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hcfD h),
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfEq h),
        (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hflEq h)⟩
  | movzx8 dst src =>
    simp only [checkK1MemInstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
    have hs1 := k1Mem_setReg64_secret (s := s1) hchk.1 (BitVec.zeroExtend 64 (X86_64MemSem.getReg8 s1 src))
    have hs2 := k1Mem_setReg64_secret (s := s2) hchk.1 (BitVec.zeroExtend 64 (X86_64MemSem.getReg8 s2 src))
    apply k1Mem_mode_weaken hchk.2
    exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
      by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
      by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
      by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
      by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
      by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
      by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
      (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfD h),
      (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hcfD h),
      (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfEq h),
      (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hflEq h)⟩
  | loadZx8 dst ea =>
    simp only [checkK1MemInstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    have hea := k1Mem_ea_eq hbase hchk.1.2
    refine ⟨fun _ => by simp only [k1MemInstLeakEvents, hi, hea], ?_⟩
    simp only [X86_64MemSem.execMemInstr]
    have hrm : ∀ (s : X86_64MemSem.MemState) (addr : BitVec 64),
        let r := X86_64MemSem.readMem8Checked s addr
        r.2.rdi = s.rdi ∧ r.2.rsi = s.rsi ∧ r.2.rdx = s.rdx ∧ r.2.rsp = s.rsp ∧
        r.2.rspDirty = s.rspDirty ∧ r.2.stackAlloc = s.stackAlloc ∧ r.2.stack = s.stack ∧
        r.2.readable = s.readable ∧ r.2.writable = s.writable ∧ r.2.flags = s.flags := by
      intro s addr
      unfold X86_64MemSem.readMem8Checked
      cases s.stackAlloc <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hr1 := hrm s1 (X86_64MemSem.evalMemAddr s1 ea)
    have hr2 := hrm s2 (X86_64MemSem.evalMemAddr s2 ea)
    have hs1 := k1Mem_setReg64_secret
      (s := (X86_64MemSem.readMem8Checked s1 (X86_64MemSem.evalMemAddr s1 ea)).2) hchk.1.1
      (BitVec.zeroExtend 64 (X86_64MemSem.readMem8Checked s1 (X86_64MemSem.evalMemAddr s1 ea)).1)
    have hs2 := k1Mem_setReg64_secret
      (s := (X86_64MemSem.readMem8Checked s2 (X86_64MemSem.evalMemAddr s2 ea)).2) hchk.1.1
      (BitVec.zeroExtend 64 (X86_64MemSem.readMem8Checked s2 (X86_64MemSem.evalMemAddr s2 ea)).1)
    apply k1Mem_mode_weaken hchk.2
    exact ⟨by rw [hs1.1, hs2.1, hr1.1, hr2.1]; exact hrdi,
      by rw [hs1.2.1, hs2.2.1, hr1.2.1, hr2.2.1]; exact hrsi,
      by rw [hs1.2.2.1, hs2.2.2.1, hr1.2.2.1, hr2.2.2.1]; exact hrdx,
      by rw [hs1.2.2.2.1, hs2.2.2.2.1, hr1.2.2.2.1, hr2.2.2.2.1]; exact hrsp,
      by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1, hr1.2.2.2.2.1, hr2.2.2.2.2.1]; exact hdirty,
      by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1, hr1.2.2.2.2.2.1, hr2.2.2.2.2.2.1]; exact halloc,
      by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.1]; exact hstk,
      by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.1]; exact hread,
      by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1, hr1.2.2.2.2.2.2.2.2.1, hr2.2.2.2.2.2.2.2.2.1]; exact hwrite,
      (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2, hr1.2.2.2.2.2.2.2.2.2, hr2.2.2.2.2.2.2.2.2.2]; exact hzfD h),
      (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2, hr1.2.2.2.2.2.2.2.2.2, hr2.2.2.2.2.2.2.2.2.2]; exact hcfD h),
      (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2, hr1.2.2.2.2.2.2.2.2.2, hr2.2.2.2.2.2.2.2.2.2]; exact hzfEq h),
      (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2, hr1.2.2.2.2.2.2.2.2.2, hr2.2.2.2.2.2.2.2.2.2]; exact hflEq h)⟩
  | store w ea src =>
    cases w with
    | w32 => simp [checkK1MemInstrCt, hi] at hchk
    | w64 =>
      simp only [checkK1MemInstrCt, hi, Bool.and_eq_true] at hchk
      have hea := k1Mem_ea_eq hbase hchk.1
      refine ⟨fun _ => by simp only [k1MemInstLeakEvents, hi, hea], ?_⟩
      simp only [X86_64MemSem.execMemInstr]
      have hwm : ∀ (s : X86_64MemSem.MemState) (addr v : BitVec 64),
          let t := X86_64MemSem.writeMem64Checked s addr v
          t.rdi = s.rdi ∧ t.rsi = s.rsi ∧ t.rdx = s.rdx ∧ t.rsp = s.rsp ∧
          t.rspDirty = s.rspDirty ∧ t.stackAlloc = s.stackAlloc ∧ t.stack = s.stack ∧
          t.readable = s.readable ∧ t.writable = s.writable ∧ t.flags = s.flags := by
        intro s addr v
        unfold X86_64MemSem.writeMem64Checked
        cases s.stackAlloc <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hw1 := hwm s1 (X86_64MemSem.evalMemAddr s1 ea) (X86_64MemSem.getReg64 s1 src)
      have hw2 := hwm s2 (X86_64MemSem.evalMemAddr s2 ea) (X86_64MemSem.getReg64 s2 src)
      apply k1Mem_mode_weaken hchk.2
      exact ⟨by rw [hw1.1, hw2.1]; exact hrdi, by rw [hw1.2.1, hw2.2.1]; exact hrsi,
        by rw [hw1.2.2.1, hw2.2.2.1]; exact hrdx, by rw [hw1.2.2.2.1, hw2.2.2.2.1]; exact hrsp,
        by rw [hw1.2.2.2.2.1, hw2.2.2.2.2.1]; exact hdirty,
        by rw [hw1.2.2.2.2.2.1, hw2.2.2.2.2.2.1]; exact halloc,
        by rw [hw1.2.2.2.2.2.2.1, hw2.2.2.2.2.2.2.1]; exact hstk,
        by rw [hw1.2.2.2.2.2.2.2.1, hw2.2.2.2.2.2.2.2.1]; exact hread,
        by rw [hw1.2.2.2.2.2.2.2.2.1, hw2.2.2.2.2.2.2.2.2.1]; exact hwrite,
        (fun h => by rw [hw1.2.2.2.2.2.2.2.2.2, hw2.2.2.2.2.2.2.2.2.2]; exact hzfD h),
        (fun h => by rw [hw1.2.2.2.2.2.2.2.2.2, hw2.2.2.2.2.2.2.2.2.2]; exact hcfD h),
        (fun h => by rw [hw1.2.2.2.2.2.2.2.2.2, hw2.2.2.2.2.2.2.2.2.2]; exact hzfEq h),
        (fun h => by rw [hw1.2.2.2.2.2.2.2.2.2, hw2.2.2.2.2.2.2.2.2.2]; exact hflEq h)⟩
  | aluRR w op dst src =>
    cases op with
    | xor =>
      simp only [checkK1MemInstrCt, hi, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
      rcases hchk with ⟨⟨hsec, rfl⟩, hle⟩
      refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
      have hregSelf : X86_64MemSem.regEqb dst dst = true := by cases dst <;> rfl
      cases w with
      | w64 =>
        simp only [X86_64MemSem.execMemInstr, hregSelf]
        have hs1 := k1Mem_setReg64_secret (s := s1) hsec 0#64
        have hs2 := k1Mem_setReg64_secret (s := s2) hsec 0#64
        apply k1Mem_mode_weaken hle
        exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
          by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
          by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
          by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
          by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
          by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
          by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
          (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
      | w32 =>
        simp only [X86_64MemSem.execMemInstr, hregSelf]
        have hs1 := k1Mem_setReg64_secret (s := s1) hsec 0#64
        have hs2 := k1Mem_setReg64_secret (s := s2) hsec 0#64
        apply k1Mem_mode_weaken hle
        exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
          by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
          by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
          by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
          by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
          by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
          by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
          (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | and =>
      simp only [checkK1MemInstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
      cases w with
      | w64 =>
        simp only [X86_64MemSem.execMemInstr, X86_64MemSem.aluEval]
        have hs1 := k1Mem_setReg64_secret (s := s1) hchk.1
          (X86_64MemSem.getReg64 s1 dst &&& X86_64MemSem.getReg64 s1 src)
        have hs2 := k1Mem_setReg64_secret (s := s2) hchk.1
          (X86_64MemSem.getReg64 s2 dst &&& X86_64MemSem.getReg64 s2 src)
        apply k1Mem_mode_weaken hchk.2
        exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
          by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
          by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
          by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
          by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
          by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
          by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
          (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
      | w32 =>
        simp only [X86_64MemSem.execMemInstr, X86_64MemSem.aluEval]
        have hs1 := k1Mem_setReg32_secret (s := s1) hchk.1
          (X86_64MemSem.getReg32 s1 dst &&& X86_64MemSem.getReg32 s1 src)
        have hs2 := k1Mem_setReg32_secret (s := s2) hchk.1
          (X86_64MemSem.getReg32 s2 dst &&& X86_64MemSem.getReg32 s2 src)
        apply k1Mem_mode_weaken hchk.2
        exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
          by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
          by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
          by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
          by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
          by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
          by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
          (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | add =>
      simp only [checkK1MemInstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
      cases w with
      | w64 =>
        simp only [X86_64MemSem.execMemInstr, X86_64MemSem.aluEval]
        have hs1 := k1Mem_setReg64_secret (s := s1) hchk.1
          (X86_64MemSem.getReg64 s1 dst + X86_64MemSem.getReg64 s1 src)
        have hs2 := k1Mem_setReg64_secret (s := s2) hchk.1
          (X86_64MemSem.getReg64 s2 dst + X86_64MemSem.getReg64 s2 src)
        apply k1Mem_mode_weaken hchk.2
        exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
          by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
          by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
          by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
          by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
          by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
          by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
          (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
      | w32 =>
        simp only [X86_64MemSem.execMemInstr, X86_64MemSem.aluEval]
        have hs1 := k1Mem_setReg32_secret (s := s1) hchk.1
          (X86_64MemSem.getReg32 s1 dst + X86_64MemSem.getReg32 s1 src)
        have hs2 := k1Mem_setReg32_secret (s := s2) hchk.1
          (X86_64MemSem.getReg32 s2 dst + X86_64MemSem.getReg32 s2 src)
        apply k1Mem_mode_weaken hchk.2
        exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
          by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
          by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
          by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
          by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
          by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
          by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
          (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | sub | or | cmp => simp [checkK1MemInstrCt, hi] at hchk
  | alu8RR op dst src =>
    cases op with
    | or =>
      simp only [checkK1MemInstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
      simp only [X86_64MemSem.execMemInstr, X86_64MemSem.aluEval]
      have hs1 := k1Mem_setReg8_secret (s := s1) hchk.1
        (X86_64MemSem.getReg8 s1 dst ||| X86_64MemSem.getReg8 s1 src)
      have hs2 := k1Mem_setReg8_secret (s := s2) hchk.1
        (X86_64MemSem.getReg8 s2 dst ||| X86_64MemSem.getReg8 s2 src)
      apply k1Mem_mode_weaken hchk.2
      exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
        by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
        by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
        by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
        by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
        by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
        by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
        (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | add | sub | and | xor | cmp => simp [checkK1MemInstrCt, hi] at hchk
  | alu8RI op dst imm =>
    cases op with
    | and =>
      simp only [checkK1MemInstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
      simp only [X86_64MemSem.execMemInstr, X86_64MemSem.aluEval]
      have hs1 := k1Mem_setReg8_secret (s := s1) hchk.1
        (X86_64MemSem.getReg8 s1 dst &&& imm)
      have hs2 := k1Mem_setReg8_secret (s := s2) hchk.1
        (X86_64MemSem.getReg8 s2 dst &&& imm)
      apply k1Mem_mode_weaken hchk.2
      exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
        by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
        by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
        by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
        by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
        by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
        by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
        (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    | cmp =>
      simp only [checkK1MemInstrCt, hi, Bool.or_eq_true] at hchk
      refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
      simp only [X86_64MemSem.execMemInstr]
      rcases hchk with hle1 | hle2
      · apply k1Mem_mode_weaken hle1
        exact ⟨hrdi, hrsi, hrdx, hrsp, hdirty, halloc, hstk, hread, hwrite,
          (fun _ => ⟨by simp [X86_64MemSem.aluEval, X86_64MemSem.subFlags],
                     by simp [X86_64MemSem.aluEval, X86_64MemSem.subFlags]⟩),
          (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
      · apply k1Mem_mode_weaken hle2
        exact ⟨hrdi, hrsi, hrdx, hrsp, hdirty, halloc, hstk, hread, hwrite,
          (fun h => by cases h),
          (fun _ => ⟨by simp [X86_64MemSem.aluEval, X86_64MemSem.subFlags],
                     by simp [X86_64MemSem.aluEval, X86_64MemSem.subFlags]⟩),
          (fun h => by cases h), (fun h => by cases h)⟩
    | add | sub | or | xor => simp [checkK1MemInstrCt, hi] at hchk
  | shift w op dst cnt =>
    cases w with
    | w32 | w16 => simp [checkK1MemInstrCt, hi] at hchk
    | w64 =>
      cases op with
      | shr =>
        simp only [checkK1MemInstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
        refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
        dsimp only [X86_64MemSem.execMemInstr]
        have hs1 := k1Mem_setReg64_secret (s := s1) hchk.1
          (X86_64MemSem.execShift64 .shr (X86_64MemSem.getReg64 s1 dst) cnt s1).1
        have hs2 := k1Mem_setReg64_secret (s := s2) hchk.1
          (X86_64MemSem.execShift64 .shr (X86_64MemSem.getReg64 s2 dst) cnt s2).1
        apply k1Mem_mode_weaken hchk.2
        exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
          by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
          by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
          by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
          by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
          by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
          by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
          (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
      | shl | sar | rol | ror => simp [checkK1MemInstrCt, hi] at hchk
  | setcc cc dst =>
    cases cc with
    | e =>
      simp only [checkK1MemInstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      have h1 := k1Mem_mode_weaken hchk.1.2 hbase
      have ⟨hz1, hz2⟩ := h1.2.2.2.2.2.2.2.2.2.1 rfl
      refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
      cases hzf1 : s1.flags.zf with
      | none => rw [hzf1] at hz1; cases hz1
      | some b1 =>
        cases hzf2 : s2.flags.zf with
        | none => rw [hzf2] at hz2; cases hz2
        | some b2 =>
          simp only [X86_64MemSem.execMemInstr, X86_64MemSem.evalCond, hzf1, hzf2]
          have hs1 := k1Mem_setReg8_secret (s := s1) hchk.1.1 (cond b1 1#8 0#8)
          have hs2 := k1Mem_setReg8_secret (s := s2) hchk.1.1 (cond b2 1#8 0#8)
          apply k1Mem_mode_weaken hchk.2
          exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
            by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
            by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
            by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
            by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
            by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
            by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
            (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfD h),
            (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hcfD h),
            (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfEq h),
            (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hflEq h)⟩
    | b =>
      simp only [checkK1MemInstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      have h1 := k1Mem_mode_weaken hchk.1.2 hbase
      have ⟨hc1, hc2⟩ := h1.2.2.2.2.2.2.2.2.2.2.1 rfl
      refine ⟨fun _ => by simp [k1MemInstLeakEvents, hi], ?_⟩
      cases hcf1 : s1.flags.cf with
      | none => rw [hcf1] at hc1; cases hc1
      | some b1 =>
        cases hcf2 : s2.flags.cf with
        | none => rw [hcf2] at hc2; cases hc2
        | some b2 =>
          simp only [X86_64MemSem.execMemInstr, X86_64MemSem.evalCond, hcf1, hcf2]
          have hs1 := k1Mem_setReg8_secret (s := s1) hchk.1.1 (cond b1 1#8 0#8)
          have hs2 := k1Mem_setReg8_secret (s := s2) hchk.1.1 (cond b2 1#8 0#8)
          apply k1Mem_mode_weaken hchk.2
          exact ⟨by rw [hs1.1, hs2.1]; exact hrdi, by rw [hs1.2.1, hs2.2.1]; exact hrsi,
            by rw [hs1.2.2.1, hs2.2.2.1]; exact hrdx, by rw [hs1.2.2.2.1, hs2.2.2.2.1]; exact hrsp,
            by rw [hs1.2.2.2.2.1, hs2.2.2.2.2.1]; exact hdirty,
            by rw [hs1.2.2.2.2.2.1, hs2.2.2.2.2.2.1]; exact halloc,
            by rw [hs1.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.1]; exact hstk,
            by rw [hs1.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.1]; exact hread,
            by rw [hs1.2.2.2.2.2.2.2.2.1, hs2.2.2.2.2.2.2.2.2.1]; exact hwrite,
            (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfD h),
            (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hcfD h),
            (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hzfEq h),
            (fun h => by rw [hs1.2.2.2.2.2.2.2.2.2, hs2.2.2.2.2.2.2.2.2.2]; exact hflEq h)⟩
    | _ => simp [checkK1MemInstrCt, hi] at hchk
  | _ => simp [checkK1MemInstrCt, hi] at hchk

private theorem checkK1MemProgCt_sound {prog : List X86_64MemSem.DecodedMemInstr}
    {modes : List (Nat × Nat)}
    (hprog : checkK1MemProgCt prog modes = true)
    (baseOff : Nat) (retAddr : BitVec 64) :
    ∀ (fuel pc : Nat) (s1 s2 : X86_64MemSem.MemState),
      K1MemCtRel (k1LookupMode modes pc) s1 s2 →
      execK1MemLoopLogged baseOff fuel prog pc retAddr s1 =
        execK1MemLoopLogged baseOff fuel prog pc retAddr s2
  | 0, _, _, _, _ => rfl
  | fuel + 1, pc, s1, s2, hrel => by
    unfold execK1MemLoopLogged
    cases hfind : X86_64MemSem.findInstr prog pc with
    | none => rfl
    | some d =>
      have hmem : d ∈ prog := findInstr_mem_prog hfind
      have hoff : d.offset = pc := findInstr_offset_eq hfind
      have hchk : checkK1MemInstrCt modes d = true :=
        (List.all_eq_true.mp hprog) d hmem
      have hrelD : K1MemCtRel (k1LookupMode modes d.offset) s1 s2 := hoff.symm ▸ hrel
      cases hi : d.instr with
      | ret =>
        simp only [k1MemInstLeakEvents, hi, X86_64MemSem.getReg64, hrelD.2.2.2.1]
      | jmp tgt =>
        simp only [checkK1MemInstrCt, hi] at hchk
        simp only [k1MemInstLeakEvents, hi]
        exact congrArg _ (checkK1MemProgCt_sound hprog baseOff retAddr fuel tgt s1 s2
          (k1Mem_mode_weaken hchk hrelD))
      | jcc cc tgt =>
        cases cc with
        | le =>
          simp only [checkK1MemInstrCt, hi, Bool.and_eq_true] at hchk
          have hfl := (k1Mem_mode_weaken hchk.1.1 hrelD).2.2.2.2.2.2.2.2.2.2.2.2 rfl
          simp only [k1MemInstLeakEvents, hi, hfl]
          cases X86_64MemSem.evalCond .le s2.flags with
          | none => rfl
          | some taken =>
            cases taken with
            | true =>
              simp only [↓reduceIte]
              exact congrArg _ (checkK1MemProgCt_sound hprog baseOff retAddr fuel tgt s1 s2
                (k1Mem_mode_weaken hchk.1.2 hrelD))
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact congrArg _ (checkK1MemProgCt_sound hprog baseOff retAddr fuel d.nextPc s1 s2
                (k1Mem_mode_weaken hchk.2 hrelD))
        | ne =>
          simp only [checkK1MemInstrCt, hi, Bool.and_eq_true] at hchk
          have hzf := (k1Mem_mode_weaken hchk.1.1 hrelD).2.2.2.2.2.2.2.2.2.2.2.1 rfl
          simp only [k1MemInstLeakEvents, hi, X86_64MemSem.evalCond, hzf]
          cases hzf2 : s2.flags.zf with
          | none => rfl
          | some b =>
            cases b with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              exact congrArg _ (checkK1MemProgCt_sound hprog baseOff retAddr fuel tgt s1 s2
                (k1Mem_mode_weaken hchk.1.2 hrelD))
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact congrArg _ (checkK1MemProgCt_sound hprog baseOff retAddr fuel d.nextPc s1 s2
                (k1Mem_mode_weaken hchk.2 hrelD))
        | _ => simp [checkK1MemInstrCt, hi] at hchk
      | _ =>
        have hstep := k1Mem_step_ct (d := d) hchk hrelD
          ⟨(fun _ _ h => by rw [hi] at h; cases h),
           (fun _ h => by rw [hi] at h; cases h),
           (fun h => by rw [hi] at h; cases h)⟩
        rcases hstep with ⟨hevs, hst⟩
        have hevs0 := hevs baseOff
        dsimp only
        rw [hevs0, hi]
        dsimp only
        cases hx1 : X86_64MemSem.execMemInstr s1 d.instr with
        | none =>
          rw [hx1] at hst
          rw [← hi, hx1]
          cases hx2 : X86_64MemSem.execMemInstr s2 d.instr with
          | none => rfl
          | some _ => rw [hx2] at hst; exact False.elim hst
        | some t1 =>
          rw [hx1] at hst
          rw [← hi, hx1]
          cases hx2 : X86_64MemSem.execMemInstr s2 d.instr with
          | none => rw [hx2] at hst; exact False.elim hst
          | some t2 =>
            rw [hx2] at hst
            exact congrArg _ (checkK1MemProgCt_sound hprog baseOff retAddr fuel d.nextPc t1 t2 hst)

private def k1FastCtModes : List (Nat × Nat) := [(5, 4), (47, 2), (63, 3)]
private def k1BaseCtModes : List (Nat × Nat) :=
  [(3, 4), (22, 1), (29, 1), (36, 1), (43, 1), (50, 1), (68, 1), (88, 3)]

private theorem k1Fast_ct_checked :
    (match X86_64MemSem.decodeProgram X86_64LoopInv.k1FastBytes with
     | some p => checkK1MemProgCt p k1FastCtModes
     | none => false) = true := by
  decide +kernel

private theorem k1Base_ct_checked :
    (match X86_64MemSem.decodeProgram X86_64LoopInv.k1BaseBytes with
     | some p => checkK1MemProgCt p k1BaseCtModes
     | none => false) = true := by
  decide +kernel

private theorem k1Avx2_memDecode_none :
    X86_64MemSem.decodeProgram X86_64Avx2Sem.k1Avx2Bytes = none := by
  decide +kernel

/-! ### Static Secret-Memory CT Checker for `X86_64Avx2Sem.DecodedAvx2Instr` (`k1Avx2` 231 B) -/

private def isK1Avx2CorePubReg (r : X86_64MemSem.Reg) : Bool :=
  match r with
  | .rdi | .rsi | .rdx | .r8 | .rsp => true
  | _ => false

private def isK1Avx2PubReg (rcxPub : Bool) (r : X86_64MemSem.Reg) : Bool :=
  isK1Avx2CorePubReg r || (rcxPub && r == .rcx)

private def k1Avx2EaPub (rcxPub : Bool) (ea : X86_64Avx2Sem.Avx2MemAddr) : Bool :=
  (match ea.base with | none => true | some r => isK1Avx2PubReg rcxPub r) &&
  (match ea.index with | none => true | some r => isK1Avx2PubReg rcxPub r)

private def k1Avx2RcxPubAt (pc : Nat) : Bool :=
  decide (0x64 ≤ pc ∧ pc ≤ 0xAB)

private def k1Avx2FlModeAt (pc : Nat) : Nat :=
  if pc == 0x05 || pc == 0x12 || pc == 0xAB || pc == 0xB3 || pc == 0xE1 then 4
  else if pc == 0xCB then 2
  else 0

private def checkK1Avx2InstrCt (d : X86_64Avx2Sem.DecodedAvx2Instr) : Bool :=
  let rIn := k1Avx2RcxPubAt d.pc
  let rOut := k1Avx2RcxPubAt d.nextPc
  let mIn := k1Avx2FlModeAt d.pc
  let mOut := k1Avx2FlModeAt d.nextPc
  let rcxPres := !rOut || rIn
  match d.instr with
  | .ret => true
  | .nop => rcxPres && k1MemModeLe mOut mIn
  | .vzeroupper => rcxPres && k1MemModeLe mOut mIn
  | .jmp tgt => (!k1Avx2RcxPubAt tgt || rIn) && k1MemModeLe (k1Avx2FlModeAt tgt) mIn
  | .jcc _ tgt =>
      k1MemModeLe 4 mIn &&
      (!k1Avx2RcxPubAt tgt || rIn) && k1MemModeLe (k1Avx2FlModeAt tgt) mIn &&
      rcxPres && k1MemModeLe mOut mIn
  | .test64RR lhs rhs =>
      isK1Avx2PubReg rIn lhs && isK1Avx2PubReg rIn rhs && rcxPres && k1MemModeLe mOut 4
  | .cmp64RR lhs rhs =>
      isK1Avx2PubReg rIn lhs && isK1Avx2PubReg rIn rhs && rcxPres && k1MemModeLe mOut 4
  | .cmp64RI lhs _ =>
      isK1Avx2PubReg rIn lhs && rcxPres && k1MemModeLe mOut 4
  | .cmp8RI _ _ =>
      rcxPres && (mOut == 0 || mOut == 2)
  | .xor32RR dst src =>
      ((dst == src && !isK1Avx2PubReg rOut dst) || (dst == src && dst == .r8)) &&
      (dst == .rcx || rcxPres) && k1MemModeLe mOut 0
  | .and32RR dst _ => !isK1Avx2PubReg rOut dst && (dst != .rcx || !rOut) && rcxPres && k1MemModeLe mOut 0
  | .and64RI dst _ =>
      (if isK1Avx2PubReg rOut dst then isK1Avx2PubReg rIn dst else true) &&
      (dst == .rcx || rcxPres) && k1MemModeLe mOut 0
  | .add64RR dst _ => !isK1Avx2PubReg rOut dst && (dst != .rcx || !rOut) && rcxPres && k1MemModeLe mOut 0
  | .add64RI dst _ =>
      (if isK1Avx2PubReg rOut dst then isK1Avx2PubReg rIn dst else true) &&
      (dst == .rcx || rcxPres) && k1MemModeLe mOut 0
  | .inc64R dst =>
      (if isK1Avx2PubReg rOut dst then isK1Avx2PubReg rIn dst else true) &&
      (dst == .rcx || rcxPres) && k1MemModeLe mOut 0
  | .not32R dst => !isK1Avx2PubReg rOut dst && rcxPres && k1MemModeLe mOut mIn
  | .mov32RI dst _ => (!isK1Avx2PubReg rOut dst || dst == .rcx) && (dst == .rcx || rcxPres) && k1MemModeLe mOut mIn
  | .mov64RI dst _ => !isK1Avx2PubReg rOut dst && (dst != .rcx || !rOut) && rcxPres && k1MemModeLe mOut mIn
  | .mov64RR dst src =>
      (if isK1Avx2PubReg rOut dst then isK1Avx2PubReg rIn src else true) &&
      (dst == .rcx || rcxPres) && k1MemModeLe mOut mIn
  | .movzblRM dst ea =>
      !isK1Avx2PubReg rOut dst && k1Avx2EaPub rIn ea && (dst != .rcx || !rOut) &&
      (dst == .rcx || rcxPres) && k1MemModeLe mOut mIn
  | .mov64MR ea _ => k1Avx2EaPub rIn ea && rcxPres && k1MemModeLe mOut mIn
  | .shr64RCl dst => !isK1Avx2PubReg rOut dst && (dst != .rcx || !rOut) && rcxPres && k1MemModeLe mOut 0
  | .setcc8 .b dst => !isK1Avx2PubReg rOut dst && k1MemModeLe 2 mIn && rcxPres && k1MemModeLe mOut mIn
  | .popcnt32 dst _ => !isK1Avx2PubReg rOut dst && (dst != .rcx || !rOut) && rcxPres && k1MemModeLe mOut 0
  | .vmovdquLoad _ _ (.mem ea) => k1Avx2EaPub rIn ea && rcxPres && k1MemModeLe mOut mIn
  | .vmovdFromR32 _ _ | .vmovqFromR64 _ _ | .vpbroadcastb _ _ (.reg _)
  | .vpunpcklqdq _ _ _ (.reg _) | .vinserti128 _ _ (.reg _) _
  | .vpxor _ _ _ (.reg _) | .vpand _ _ _ (.reg _) | .vpcmpeqb _ _ _ (.reg _)
  | .vpsrlwImm _ _ _ _ | .vpshufb _ _ _ (.reg _) => rcxPres && k1MemModeLe mOut mIn
  | .vpmovmskb _ dst _ => !isK1Avx2PubReg rOut dst && (dst != .rcx || !rOut) && rcxPres && k1MemModeLe mOut mIn
  | _ => false

private def checkK1Avx2ProgCt (prog : List X86_64Avx2Sem.DecodedAvx2Instr) : Bool :=
  prog.all checkK1Avx2InstrCt

private def K1Avx2CtRel (rcxPub : Bool) (mode : Nat) (s1 s2 : X86_64Avx2Sem.Avx2State) : Prop :=
  s1.rdi = s2.rdi ∧ s1.rsi = s2.rsi ∧ s1.rdx = s2.rdx ∧ s1.r8 = s2.r8 ∧ s1.rsp = s2.rsp ∧
  s1.readable = s2.readable ∧ s1.writable = s2.writable ∧
  (rcxPub = true → s1.rcx = s2.rcx) ∧
  (mode = 2 → s1.flags.cf.isSome = true ∧ s2.flags.cf.isSome = true) ∧
  (mode = 4 → s1.flags = s2.flags)

private theorem k1Avx2_pubReg_eq {rcxPub : Bool} {mode : Nat} {s1 s2 : X86_64Avx2Sem.Avx2State}
    (hrel : K1Avx2CtRel rcxPub mode s1 s2) {r : X86_64MemSem.Reg} (hr : isK1Avx2PubReg rcxPub r = true) :
    X86_64Avx2Sem.getGpr64 s1 r = X86_64Avx2Sem.getGpr64 s2 r := by
  cases r <;> simp [isK1Avx2PubReg, isK1Avx2CorePubReg] at hr
  · exact hrel.2.2.2.2.2.2.2.1 hr
  · exact hrel.2.2.1
  · exact hrel.2.2.2.2.1
  · exact hrel.2.1
  · exact hrel.1
  · exact hrel.2.2.2.1

private theorem k1Avx2_ea_eq {rcxPub : Bool} {mode : Nat} {s1 s2 : X86_64Avx2Sem.Avx2State}
    (hrel : K1Avx2CtRel rcxPub mode s1 s2) {ea : X86_64Avx2Sem.Avx2MemAddr} (hea : k1Avx2EaPub rcxPub ea = true) :
    X86_64Avx2Sem.evalAvx2Addr s1 ea = X86_64Avx2Sem.evalAvx2Addr s2 ea := by
  rcases ea with ⟨base, idx, scale, disp⟩
  simp only [k1Avx2EaPub, Bool.and_eq_true] at hea
  unfold X86_64Avx2Sem.evalAvx2Addr
  cases base with
  | none =>
    cases idx with
    | none => rfl
    | some ri =>
      have hi := k1Avx2_pubReg_eq hrel hea.2
      dsimp only; rw [hi]
  | some rb =>
    have hb := k1Avx2_pubReg_eq hrel hea.1
    cases idx with
    | none => dsimp only; rw [hb]
    | some ri =>
      have hi := k1Avx2_pubReg_eq hrel hea.2
      dsimp only; rw [hb, hi]

private theorem k1Avx2_rel_weaken {r1 r2 : Bool} {m1 m2 : Nat} {s1 s2 : X86_64Avx2Sem.Avx2State}
    (hr : (!r2 || r1) = true) (hm : k1MemModeLe m2 m1 = true)
    (hrel : K1Avx2CtRel r1 m1 s1 s2) :
    K1Avx2CtRel r2 m2 s1 s2 := by
  refine ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1,
    hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro hr2; subst hr2; simp at hr; exact hrel.2.2.2.2.2.2.2.1 hr
  · intro hm2; subst hm2; simp only [k1MemModeLe, beq_iff_eq] at hm; subst hm
    exact hrel.2.2.2.2.2.2.2.2.1 rfl
  · intro hm4; subst hm4; simp only [k1MemModeLe, beq_iff_eq] at hm; subst hm
    exact hrel.2.2.2.2.2.2.2.2.2 rfl

private theorem k1Avx2_setGpr64_other {s1 s2 : X86_64Avx2Sem.Avx2State} {r1 r2 : Bool} {m : Nat}
    {dst : X86_64MemSem.Reg} {v1 v2 : BitVec 64}
    (hrel : K1Avx2CtRel r1 m s1 s2)
    (hdst : isK1Avx2PubReg r2 dst = true → v1 = v2)
    (hrcx : (dst == .rcx || (!r2 || r1)) = true) :
    (X86_64Avx2Sem.setGpr64 s1 dst v1).rdi = (X86_64Avx2Sem.setGpr64 s2 dst v2).rdi ∧
    (X86_64Avx2Sem.setGpr64 s1 dst v1).rsi = (X86_64Avx2Sem.setGpr64 s2 dst v2).rsi ∧
    (X86_64Avx2Sem.setGpr64 s1 dst v1).rdx = (X86_64Avx2Sem.setGpr64 s2 dst v2).rdx ∧
    (X86_64Avx2Sem.setGpr64 s1 dst v1).r8 = (X86_64Avx2Sem.setGpr64 s2 dst v2).r8 ∧
    (X86_64Avx2Sem.setGpr64 s1 dst v1).rsp = (X86_64Avx2Sem.setGpr64 s2 dst v2).rsp ∧
    (X86_64Avx2Sem.setGpr64 s1 dst v1).readable = (X86_64Avx2Sem.setGpr64 s2 dst v2).readable ∧
    (X86_64Avx2Sem.setGpr64 s1 dst v1).writable = (X86_64Avx2Sem.setGpr64 s2 dst v2).writable ∧
    (r2 = true → (X86_64Avx2Sem.setGpr64 s1 dst v1).rcx = (X86_64Avx2Sem.setGpr64 s2 dst v2).rcx) ∧
    (X86_64Avx2Sem.setGpr64 s1 dst v1).flags = s1.flags ∧
    (X86_64Avx2Sem.setGpr64 s2 dst v2).flags = s2.flags := by
  cases dst <;> simp only [X86_64Avx2Sem.setGpr64]
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, hrel.2.2.2.2.2.1, hrel.2.2.2.2.2.2.1, ?_, trivial, trivial⟩
    · first | exact hrel.1 | exact hdst (by simp [isK1Avx2PubReg, isK1Avx2CorePubReg])
    · first | exact hrel.2.1 | exact hdst (by simp [isK1Avx2PubReg, isK1Avx2CorePubReg])
    · first | exact hrel.2.2.1 | exact hdst (by simp [isK1Avx2PubReg, isK1Avx2CorePubReg])
    · first | exact hrel.2.2.2.1 | exact hdst (by simp [isK1Avx2PubReg, isK1Avx2CorePubReg])
    · first | exact hrel.2.2.2.2.1 | exact hdst (by simp [isK1Avx2PubReg, isK1Avx2CorePubReg])
    · intro hr2
      first
      | exact hdst (by simp [isK1Avx2PubReg, hr2])
      | (simp [hr2] at hrcx; exact hrel.2.2.2.2.2.2.2.1 hrcx)

private theorem findAvx2Instr_mem_prog {prog : List X86_64Avx2Sem.DecodedAvx2Instr} {pc : Nat}
    {d : X86_64Avx2Sem.DecodedAvx2Instr} (h : X86_64Avx2Sem.findAvx2Instr prog pc = some d) :
    d ∈ prog := by
  induction prog with
  | nil => cases h
  | cons hd tl ih =>
    unfold X86_64Avx2Sem.findAvx2Instr at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

private theorem findAvx2Instr_pc_eq {prog : List X86_64Avx2Sem.DecodedAvx2Instr} {pc : Nat}
    {d : X86_64Avx2Sem.DecodedAvx2Instr} (h : X86_64Avx2Sem.findAvx2Instr prog pc = some d) :
    d.pc = pc := by
  induction prog with
  | nil => cases h
  | cons hd tl ih =>
    unfold X86_64Avx2Sem.findAvx2Instr at h
    split at h
    · rename_i heq; cases h; exact beq_iff_eq.mp heq
    · exact ih h

private theorem k1Avx2_step_ct {d : X86_64Avx2Sem.DecodedAvx2Instr}
    {s1 s2 : X86_64Avx2Sem.Avx2State}
    (hchk : checkK1Avx2InstrCt d = true)
    (hrel : K1Avx2CtRel (k1Avx2RcxPubAt d.pc) (k1Avx2FlModeAt d.pc) s1 s2)
    (hnotCtl : (∀ cc tgt, d.instr ≠ .jcc cc tgt) ∧ (∀ tgt, d.instr ≠ .jmp tgt) ∧ d.instr ≠ .ret) :
    (∀ baseOff, k1Avx2InstLeakEvents baseOff d s1 = k1Avx2InstLeakEvents baseOff d s2) ∧
    match X86_64Avx2Sem.execAvx2Instr s1 d.instr, X86_64Avx2Sem.execAvx2Instr s2 d.instr with
    | none, none => True
    | some t1, some t2 => K1Avx2CtRel (k1Avx2RcxPubAt d.nextPc) (k1Avx2FlModeAt d.nextPc) t1 t2
    | _, _ => False := by
  have hbase := hrel
  cases hi : d.instr with
  | ret => exact absurd hi hnotCtl.2.2
  | jmp tgt => exact absurd hi (hnotCtl.2.1 tgt)
  | jcc cc tgt => exact absurd hi (hnotCtl.1 cc tgt)
  | nop =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    exact ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], k1Avx2_rel_weaken hchk.1 hchk.2 hbase⟩
  | vzeroupper =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    exact k1Avx2_rel_weaken hchk.1 hchk.2 hbase
  | test64RR lhs rhs =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    have hl := k1Avx2_pubReg_eq hbase hchk.1.1.1
    have hr := k1Avx2_pubReg_eq hbase hchk.1.1.2
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    apply k1Avx2_rel_weaken hchk.1.2 hchk.2
    exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
      hbase.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.1,
      (fun h => by cases h), (fun _ => by dsimp only; rw [hl, hr])⟩
  | cmp64RR lhs rhs =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    have hl := k1Avx2_pubReg_eq hbase hchk.1.1.1
    have hr := k1Avx2_pubReg_eq hbase hchk.1.1.2
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    apply k1Avx2_rel_weaken hchk.1.2 hchk.2
    exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
      hbase.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.1,
      (fun h => by cases h), (fun _ => by dsimp only; rw [hl, hr])⟩
  | cmp64RI lhs imm =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    have hl := k1Avx2_pubReg_eq hbase hchk.1.1
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    apply k1Avx2_rel_weaken hchk.1.2 hchk.2
    exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
      hbase.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.1,
      (fun h => by cases h), (fun _ => by dsimp only; rw [hl])⟩
  | cmp8RI lhs imm =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    have hm : k1MemModeLe (k1Avx2FlModeAt d.nextPc) 2 = true := by
      rcases Bool.or_eq_true _ _ |>.mp hchk.2 with h0 | h2
      · simp [beq_iff_eq.mp h0, k1MemModeLe]
      · simp [beq_iff_eq.mp h2, k1MemModeLe]
    apply k1Avx2_rel_weaken hchk.1 hm
    exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
      hbase.2.2.2.2.2.1, hbase.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.1,
      (fun _ => ⟨by simp [X86_64Avx2Sem.subFlags8], by simp [X86_64Avx2Sem.subFlags8]⟩),
      (fun h => by cases h)⟩
  | xor32RR dst src =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    have hEq : dst = src := by rcases hchk.1.1 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    subst hEq
    have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
      (v1 := BitVec.zeroExtend 64 (X86_64Avx2Sem.getGpr32 s1 dst ^^^ X86_64Avx2Sem.getGpr32 s1 dst))
      (v2 := BitVec.zeroExtend 64 (X86_64Avx2Sem.getGpr32 s2 dst ^^^ X86_64Avx2Sem.getGpr32 s2 dst))
      hbase (fun _ => by simp [BitVec.xor_self])
      (by simpa [Bool.or_eq_true, beq_iff_eq] using hchk.1.2)
    have hrel0 : K1Avx2CtRel (k1Avx2RcxPubAt d.nextPc) 0
        { X86_64Avx2Sem.setGpr32 s1 dst (X86_64Avx2Sem.getGpr32 s1 dst ^^^ X86_64Avx2Sem.getGpr32 s1 dst) with
          flags := X86_64Avx2Sem.logicFlags32 (X86_64Avx2Sem.getGpr32 s1 dst ^^^ X86_64Avx2Sem.getGpr32 s1 dst) }
        { X86_64Avx2Sem.setGpr32 s2 dst (X86_64Avx2Sem.getGpr32 s2 dst ^^^ X86_64Avx2Sem.getGpr32 s2 dst) with
          flags := X86_64Avx2Sem.logicFlags32 (X86_64Avx2Sem.getGpr32 s2 dst ^^^ X86_64Avx2Sem.getGpr32 s2 dst) } :=
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1, (fun h => by cases h), (fun h => by cases h)⟩
    exact k1Avx2_rel_weaken (by cases k1Avx2RcxPubAt d.nextPc <;> rfl) hchk.2 hrel0
  | and32RR dst src =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
      (v1 := BitVec.zeroExtend 64 (X86_64Avx2Sem.getGpr32 s1 dst &&& X86_64Avx2Sem.getGpr32 s1 src))
      (v2 := BitVec.zeroExtend 64 (X86_64Avx2Sem.getGpr32 s2 dst &&& X86_64Avx2Sem.getGpr32 s2 src))
      hbase (fun hp => by rw [hchk.1.1.1] at hp; cases hp)
      (by simp [hchk.1.2])
    exact k1Avx2_rel_weaken (by cases k1Avx2RcxPubAt d.nextPc <;> rfl) hchk.2
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1, (fun h => by cases h), (fun h => by cases h)⟩
  | and64RI dst imm =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
      (v1 := X86_64Avx2Sem.getGpr64 s1 dst &&& imm)
      (v2 := X86_64Avx2Sem.getGpr64 s2 dst &&& imm)
      hbase (fun hp => by
        have hpIn : isK1Avx2PubReg (k1Avx2RcxPubAt d.pc) dst = true := by simpa [hp] using hchk.1.1
        rw [k1Avx2_pubReg_eq hbase hpIn])
      hchk.1.2
    exact k1Avx2_rel_weaken (by cases k1Avx2RcxPubAt d.nextPc <;> rfl) hchk.2
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1, (fun h => by cases h), (fun h => by cases h)⟩
  | add64RR dst src =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
      (v1 := X86_64Avx2Sem.getGpr64 s1 dst + X86_64Avx2Sem.getGpr64 s1 src)
      (v2 := X86_64Avx2Sem.getGpr64 s2 dst + X86_64Avx2Sem.getGpr64 s2 src)
      hbase (fun hp => by rw [hchk.1.1.1] at hp; cases hp)
      (by simp [hchk.1.2])
    exact k1Avx2_rel_weaken (by cases k1Avx2RcxPubAt d.nextPc <;> rfl) hchk.2
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1, (fun h => by cases h), (fun h => by cases h)⟩
  | add64RI dst imm =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
      (v1 := X86_64Avx2Sem.getGpr64 s1 dst + imm)
      (v2 := X86_64Avx2Sem.getGpr64 s2 dst + imm)
      hbase (fun hp => by
        have hpIn : isK1Avx2PubReg (k1Avx2RcxPubAt d.pc) dst = true := by simpa [hp] using hchk.1.1
        rw [k1Avx2_pubReg_eq hbase hpIn])
      hchk.1.2
    exact k1Avx2_rel_weaken (by cases k1Avx2RcxPubAt d.nextPc <;> rfl) hchk.2
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1, (fun h => by cases h), (fun h => by cases h)⟩
  | inc64R dst =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
      (v1 := X86_64Avx2Sem.getGpr64 s1 dst + 1#64)
      (v2 := X86_64Avx2Sem.getGpr64 s2 dst + 1#64)
      hbase (fun hp => by
        have hpIn : isK1Avx2PubReg (k1Avx2RcxPubAt d.pc) dst = true := by simpa [hp] using hchk.1.1
        rw [k1Avx2_pubReg_eq hbase hpIn])
      hchk.1.2
    exact k1Avx2_rel_weaken (by cases k1Avx2RcxPubAt d.nextPc <;> rfl) hchk.2
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1, (fun h => by cases h), (fun h => by cases h)⟩
  | not32R dst =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    simp only [X86_64Avx2Sem.execAvx2Instr, X86_64Avx2Sem.setGpr32]
    have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
      (v1 := BitVec.zeroExtend 64 (~~~ X86_64Avx2Sem.getGpr32 s1 dst))
      (v2 := BitVec.zeroExtend 64 (~~~ X86_64Avx2Sem.getGpr32 s2 dst))
      hbase (fun hp => by rw [hchk.1.1] at hp; cases hp)
      (by simp [hchk.1.2])
    exact k1Avx2_rel_weaken (by generalize k1Avx2RcxPubAt d.nextPc = b; cases b <;> rfl) hchk.2
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1,
        (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.1 h),
        (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.2 h)⟩
  | mov32RI dst imm =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    simp only [X86_64Avx2Sem.execAvx2Instr, X86_64Avx2Sem.setGpr32]
    have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
      (v1 := BitVec.zeroExtend 64 imm) (v2 := BitVec.zeroExtend 64 imm)
      hbase (fun _ => rfl) hchk.1.2
    exact k1Avx2_rel_weaken (by generalize k1Avx2RcxPubAt d.nextPc = b; cases b <;> rfl) hchk.2
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1,
        (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.1 h),
        (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.2 h)⟩
  | mov64RI dst imm =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    simp only [X86_64Avx2Sem.execAvx2Instr]
    have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
      (v1 := imm) (v2 := imm) hbase (fun _ => rfl) (by simp [hchk.1.2])
    exact k1Avx2_rel_weaken (by generalize k1Avx2RcxPubAt d.nextPc = b; cases b <;> rfl) hchk.2
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1,
        (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.1 h),
        (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.2 h)⟩
  | mov64RR dst src =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    simp only [X86_64Avx2Sem.execAvx2Instr]
    have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
      (v1 := X86_64Avx2Sem.getGpr64 s1 src) (v2 := X86_64Avx2Sem.getGpr64 s2 src)
      hbase (fun hp => by
        have hpIn : isK1Avx2PubReg (k1Avx2RcxPubAt d.pc) src = true := by simpa [hp] using hchk.1.1
        exact k1Avx2_pubReg_eq hbase hpIn)
      hchk.1.2
    exact k1Avx2_rel_weaken (by generalize k1Avx2RcxPubAt d.nextPc = b; cases b <;> rfl) hchk.2
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1,
        (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.1 h),
        (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.2 h)⟩
  | movzblRM dst ea =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    have hea := k1Avx2_ea_eq hbase hchk.1.1.1.2
    refine ⟨fun _ => by simp only [k1Avx2InstLeakEvents, hi, hea], ?_⟩
    simp only [X86_64Avx2Sem.execAvx2Instr, X86_64Avx2Sem.setGpr32, hea, hbase.2.2.2.2.2.1]
    cases NobleMemSem.inAnyRangeSpanB (X86_64Avx2Sem.evalAvx2Addr s2 ea) 1 s2.readable with
    | false => trivial
    | true =>
      simp only [↓reduceIte]
      have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
        (v1 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (NobleMemSem.readU8Bv s1.mem (X86_64Avx2Sem.evalAvx2Addr s2 ea))))
        (v2 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (NobleMemSem.readU8Bv s2.mem (X86_64Avx2Sem.evalAvx2Addr s2 ea))))
        hbase (fun hp => by rw [hchk.1.1.1.1] at hp; cases hp) hchk.1.2
      exact k1Avx2_rel_weaken (by generalize k1Avx2RcxPubAt d.nextPc = b; cases b <;> rfl) hchk.2
        ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
          hs.2.2.2.2.2.2.2.1,
          (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.1 h),
          (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.2 h)⟩
  | mov64MR ea src =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    have hea := k1Avx2_ea_eq hbase hchk.1.1
    refine ⟨fun _ => by simp only [k1Avx2InstLeakEvents, hi, hea], ?_⟩
    simp only [X86_64Avx2Sem.execAvx2Instr, hea, hbase.2.2.2.2.2.2.1]
    cases NobleMemSem.inAnyRangeSpanB (X86_64Avx2Sem.evalAvx2Addr s2 ea) 8 s2.writable with
    | false => trivial
    | true =>
      simp only [↓reduceIte]
      apply k1Avx2_rel_weaken hchk.1.2 hchk.2
      exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1,
        hbase.2.2.2.2.2.1, rfl, hbase.2.2.2.2.2.2.2.1,
        hbase.2.2.2.2.2.2.2.2.1, hbase.2.2.2.2.2.2.2.2.2⟩
  | shr64RCl dst =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
      (v1 := X86_64Avx2Sem.getGpr64 s1 dst >>> (X86_64Avx2Sem.getGpr8 s1 .rcx &&& 63#8).toNat)
      (v2 := X86_64Avx2Sem.getGpr64 s2 dst >>> (X86_64Avx2Sem.getGpr8 s2 .rcx &&& 63#8).toNat)
      hbase (fun hp => by rw [hchk.1.1.1] at hp; cases hp) (by simp [hchk.1.2])
    exact k1Avx2_rel_weaken (by generalize k1Avx2RcxPubAt d.nextPc = b; cases b <;> rfl) hchk.2
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1, (fun h => by cases h), (fun h => by cases h)⟩
  | setcc8 cc dst =>
    cases cc with
    | b =>
      simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
      have h2 := k1Avx2_rel_weaken (r1 := k1Avx2RcxPubAt d.pc) (r2 := k1Avx2RcxPubAt d.pc)
        (by cases k1Avx2RcxPubAt d.pc <;> rfl) hchk.1.1.2 hbase
      have ⟨hc1, hc2⟩ := h2.2.2.2.2.2.2.2.2.1 rfl
      refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
      cases hcf1 : s1.flags.cf with
      | none => rw [hcf1] at hc1; cases hc1
      | some b1 =>
        cases hcf2 : s2.flags.cf with
        | none => rw [hcf2] at hc2; cases hc2
        | some b2 =>
          simp only [X86_64Avx2Sem.execAvx2Instr, X86_64Avx2Sem.setGpr8, X86_64MemSem.evalCond, hcf1, hcf2]
          have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
            (v1 := (X86_64Avx2Sem.getGpr64 s1 dst &&& ~~~0xFF#64) ||| BitVec.zeroExtend 64 (if b1 = true then 1#8 else 0#8))
            (v2 := (X86_64Avx2Sem.getGpr64 s2 dst &&& ~~~0xFF#64) ||| BitVec.zeroExtend 64 (if b2 = true then 1#8 else 0#8))
            hbase (fun hp => by rw [hchk.1.1.1] at hp; cases hp) (by simp [hchk.1.2])
          exact k1Avx2_rel_weaken (by generalize k1Avx2RcxPubAt d.nextPc = b; cases b <;> rfl) hchk.2
            ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
              hs.2.2.2.2.2.2.2.1,
              (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.1 h),
              (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.2 h)⟩
    | _ => simp [checkK1Avx2InstrCt, hi] at hchk
  | popcnt32 dst src =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    simp only [X86_64Avx2Sem.execAvx2Instr, X86_64Avx2Sem.setGpr32]
    have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
      (v1 := BitVec.zeroExtend 64 (X86_64Avx2Sem.popcnt32 (X86_64Avx2Sem.getGpr32 s1 src)))
      (v2 := BitVec.zeroExtend 64 (X86_64Avx2Sem.popcnt32 (X86_64Avx2Sem.getGpr32 s2 src)))
      hbase (fun hp => by rw [hchk.1.1.1] at hp; cases hp) (by simp [hchk.1.2])
    exact k1Avx2_rel_weaken (by generalize k1Avx2RcxPubAt d.nextPc = b; cases b <;> rfl) hchk.2
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1, (fun h => by cases h), (fun h => by cases h)⟩
  | vmovdquLoad is256 dst src =>
    cases src with
    | reg _ => simp [checkK1Avx2InstrCt, hi] at hchk
    | mem ea =>
      simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
      have hea := k1Avx2_ea_eq hbase hchk.1.1
      refine ⟨fun _ => by simp only [k1Avx2InstLeakEvents, hi, hea], ?_⟩
      simp only [X86_64Avx2Sem.execAvx2Instr, X86_64Avx2Sem.readVecSrc, hea, hbase.2.2.2.2.2.1,
        Bool.false_eq_true, ↓reduceIte, Bool.true_and]
      cases NobleMemSem.inAnyRangeSpanB (X86_64Avx2Sem.evalAvx2Addr s2 ea) (if is256 then 32 else 16) s2.readable with
      | false => trivial
      | true =>
        simp only [↓reduceIte]
        exact k1Avx2_rel_weaken hchk.1.2 hchk.2 hbase
  | vmovdFromR32 dst src =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    exact ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], k1Avx2_rel_weaken hchk.1 hchk.2 hbase⟩
  | vmovqFromR64 dst src =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    exact ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], k1Avx2_rel_weaken hchk.1 hchk.2 hbase⟩
  | vpbroadcastb is256 dst src =>
    cases src with
    | mem _ => simp [checkK1Avx2InstrCt, hi] at hchk
    | reg _ =>
      simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
      exact ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], k1Avx2_rel_weaken hchk.1 hchk.2 hbase⟩
  | vpunpcklqdq is256 dst src1 src2 =>
    cases src2 with
    | mem _ => simp [checkK1Avx2InstrCt, hi] at hchk
    | reg _ =>
      simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
      exact ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], k1Avx2_rel_weaken hchk.1 hchk.2 hbase⟩
  | vinserti128 dst src1 src2 imm =>
    cases src2 with
    | mem _ => simp [checkK1Avx2InstrCt, hi] at hchk
    | reg _ =>
      simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
      exact ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], k1Avx2_rel_weaken hchk.1 hchk.2 hbase⟩
  | vpxor is256 dst src1 src2 =>
    cases src2 with
    | mem _ => simp [checkK1Avx2InstrCt, hi] at hchk
    | reg _ =>
      simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
      exact ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], k1Avx2_rel_weaken hchk.1 hchk.2 hbase⟩
  | vpand is256 dst src1 src2 =>
    cases src2 with
    | mem _ => simp [checkK1Avx2InstrCt, hi] at hchk
    | reg _ =>
      simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
      exact ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], k1Avx2_rel_weaken hchk.1 hchk.2 hbase⟩
  | vpcmpeqb is256 dst src1 src2 =>
    cases src2 with
    | mem _ => simp [checkK1Avx2InstrCt, hi] at hchk
    | reg _ =>
      simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
      exact ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], k1Avx2_rel_weaken hchk.1 hchk.2 hbase⟩
  | vpsrlwImm is256 dst src imm =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
    exact ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], k1Avx2_rel_weaken hchk.1 hchk.2 hbase⟩
  | vpshufb is256 dst tbl idx =>
    cases idx with
    | mem _ => simp [checkK1Avx2InstrCt, hi] at hchk
    | reg _ =>
      simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
      exact ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], k1Avx2_rel_weaken hchk.1 hchk.2 hbase⟩
  | vpmovmskb is256 dst src =>
    simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true, Bool.not_eq_true'] at hchk
    refine ⟨fun _ => by simp [k1Avx2InstLeakEvents, hi], ?_⟩
    simp only [X86_64Avx2Sem.execAvx2Instr, X86_64Avx2Sem.setGpr32]
    have hs := k1Avx2_setGpr64_other (r2 := k1Avx2RcxPubAt d.nextPc) (dst := dst)
      (v1 := BitVec.zeroExtend 64 (X86_64Avx2Sem.avx2Pmovmskb (X86_64Avx2Sem.getYmm s1 src) is256))
      (v2 := BitVec.zeroExtend 64 (X86_64Avx2Sem.avx2Pmovmskb (X86_64Avx2Sem.getYmm s2 src) is256))
      hbase (fun hp => by rw [hchk.1.1.1] at hp; cases hp) (by simp [hchk.1.2])
    exact k1Avx2_rel_weaken (by generalize k1Avx2RcxPubAt d.nextPc = b; cases b <;> rfl) hchk.2
      ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1,
        hs.2.2.2.2.2.2.2.1,
        (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.1 h),
        (fun h => by rw [hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2]; exact hbase.2.2.2.2.2.2.2.2.2 h)⟩
  | _ => simp [checkK1Avx2InstrCt, hi] at hchk

private theorem checkK1Avx2ProgCt_sound {prog : List X86_64Avx2Sem.DecodedAvx2Instr}
    (hprog : checkK1Avx2ProgCt prog = true)
    (baseOff : Nat) (retAddr : BitVec 64) :
    ∀ (fuel pc : Nat) (s1 s2 : X86_64Avx2Sem.Avx2State),
      K1Avx2CtRel (k1Avx2RcxPubAt pc) (k1Avx2FlModeAt pc) s1 s2 →
      execK1Avx2LoopLogged baseOff fuel prog pc retAddr s1 =
        execK1Avx2LoopLogged baseOff fuel prog pc retAddr s2
  | 0, _, _, _, _ => rfl
  | fuel + 1, pc, s1, s2, hrel => by
    unfold execK1Avx2LoopLogged
    cases hfind : X86_64Avx2Sem.findAvx2Instr prog pc with
    | none => rfl
    | some d =>
      have hmem : d ∈ prog := findAvx2Instr_mem_prog hfind
      have hpc : d.pc = pc := findAvx2Instr_pc_eq hfind
      have hchk : checkK1Avx2InstrCt d = true := (List.all_eq_true.mp hprog) d hmem
      have hrelD : K1Avx2CtRel (k1Avx2RcxPubAt d.pc) (k1Avx2FlModeAt d.pc) s1 s2 := hpc.symm ▸ hrel
      cases hi : d.instr with
      | ret =>
        simp only [k1Avx2InstLeakEvents, hi, hrelD.2.2.2.2.1]
      | jmp tgt =>
        simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
        simp only [k1Avx2InstLeakEvents, hi]
        exact congrArg _ (checkK1Avx2ProgCt_sound hprog baseOff retAddr fuel tgt s1 s2
          (k1Avx2_rel_weaken hchk.1 hchk.2 hrelD))
      | jcc cc tgt =>
        simp only [checkK1Avx2InstrCt, hi, Bool.and_eq_true] at hchk
        have hfl := (k1Avx2_rel_weaken (r1 := k1Avx2RcxPubAt d.pc) (r2 := k1Avx2RcxPubAt d.pc)
          (by cases k1Avx2RcxPubAt d.pc <;> rfl) hchk.1.1.1.1 hrelD).2.2.2.2.2.2.2.2.2 rfl
        simp only [k1Avx2InstLeakEvents, hi, hfl]
        cases X86_64MemSem.evalCond cc s2.flags with
        | none => rfl
        | some taken =>
          cases taken with
          | true =>
            simp only [↓reduceIte]
            exact congrArg _ (checkK1Avx2ProgCt_sound hprog baseOff retAddr fuel tgt s1 s2
              (k1Avx2_rel_weaken hchk.1.1.1.2 hchk.1.1.2 hrelD))
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact congrArg _ (checkK1Avx2ProgCt_sound hprog baseOff retAddr fuel d.nextPc s1 s2
              (k1Avx2_rel_weaken hchk.1.2 hchk.2 hrelD))
      | _ =>
        have hstep := k1Avx2_step_ct (d := d) hchk hrelD
          ⟨(fun _ _ h => by rw [hi] at h; cases h),
           (fun _ h => by rw [hi] at h; cases h),
           (fun h => by rw [hi] at h; cases h)⟩
        rcases hstep with ⟨hevs, hst⟩
        have hevs0 := hevs baseOff
        dsimp only
        rw [hevs0, hi]
        dsimp only
        cases hx1 : X86_64Avx2Sem.execAvx2Instr s1 d.instr with
        | none =>
          rw [hx1] at hst
          rw [← hi, hx1]
          cases hx2 : X86_64Avx2Sem.execAvx2Instr s2 d.instr with
          | none => rfl
          | some _ => rw [hx2] at hst; exact False.elim hst
        | some t1 =>
          rw [hx1] at hst
          rw [← hi, hx1]
          cases hx2 : X86_64Avx2Sem.execAvx2Instr s2 d.instr with
          | none => rw [hx2] at hst; exact False.elim hst
          | some t2 =>
            rw [hx2] at hst
            exact congrArg _ (checkK1Avx2ProgCt_sound hprog baseOff retAddr fuel d.nextPc t1 t2 hst)

private theorem k1Avx2_ct_checked :
    checkK1Avx2ProgCt X86_64Avx2Sem.k1Avx2ProgDecoded = true := by
  decide

/-- Secret-memory constant-time proof for `k1Base` (101 B) directly from decoded x86-64 instructions! -/
theorem k1Base_ct_holds (targetOff : Nat) :
    CalleeLeakageContractHolds k1ScannerInstrDerivedObserver
      (k1BaseInclusiveCallee targetOff).callee byteClassScannerLeakContract := by
  refine ⟨rfl, fun c1 c2 hpub => ?_⟩
  have hrsp : c1.rsp0 = c2.rsp0 := hpub.1
  have hret : c1.retAddr = c2.retAddr := hpub.2.1
  have hrdi : c1.rdi = c2.rdi := hpub.2.2.1 0 (by decide) rfl
  have hrsi : c1.rsi = c2.rsi := hpub.2.2.1 1 (by decide) rfl
  have hrdx : c1.rdx = c2.rdx := hpub.2.2.1 2 (by decide) rfl
  apply congrArg k1ScannerInstrDerivedObserver.observeTrace
  dsimp only [k1ScannerInstrDerivedObserver, mkFullCtObserver, k1BaseInclusiveCallee,
    X86_64InclusiveAccounting.k1BaseInclusiveCallee]
  cases hdec : X86_64MemSem.decodeProgram X86_64LoopInv.k1BaseBytes with
  | none =>
    have h0 := k1Base_ct_checked; rw [hdec] at h0; cases h0
  | some prog =>
    have hchk : checkK1MemProgCt prog k1BaseCtModes = true := by
      have h0 := k1Base_ct_checked; rw [hdec] at h0; exact h0
    dsimp only [k1ScannerTraceOfDecode]
    rw [hrsp, hret, hrdi, hrsi, hrdx]
    exact checkK1MemProgCt_sound hchk targetOff c2.retAddr _ 0 _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

/-- Secret-memory constant-time proof for `k1Fast` (69 B) directly from decoded x86-64 instructions! -/
theorem k1Fast_ct_holds (targetOff : Nat) :
    CalleeLeakageContractHolds k1ScannerInstrDerivedObserver
      (k1FastInclusiveCallee targetOff).callee byteClassScannerLeakContract := by
  refine ⟨rfl, fun c1 c2 hpub => ?_⟩
  have hrsp : c1.rsp0 = c2.rsp0 := hpub.1
  have hret : c1.retAddr = c2.retAddr := hpub.2.1
  have hrdi : c1.rdi = c2.rdi := hpub.2.2.1 0 (by decide) rfl
  have hrsi : c1.rsi = c2.rsi := hpub.2.2.1 1 (by decide) rfl
  have hrdx : c1.rdx = c2.rdx := hpub.2.2.1 2 (by decide) rfl
  apply congrArg k1ScannerInstrDerivedObserver.observeTrace
  dsimp only [k1ScannerInstrDerivedObserver, mkFullCtObserver, k1FastInclusiveCallee,
    X86_64InclusiveAccounting.k1FastInclusiveCallee]
  cases hdec : X86_64MemSem.decodeProgram X86_64LoopInv.k1FastBytes with
  | none =>
    have h0 := k1Fast_ct_checked; rw [hdec] at h0; cases h0
  | some prog =>
    have hchk : checkK1MemProgCt prog k1FastCtModes = true := by
      have h0 := k1Fast_ct_checked; rw [hdec] at h0; exact h0
    dsimp only [k1ScannerTraceOfDecode]
    rw [hrsp, hret, hrdi, hrsi, hrdx]
    exact checkK1MemProgCt_sound hchk targetOff c2.retAddr _ 0 _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       (fun h => by cases h), (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

/-- Secret-memory constant-time proof for `k1Avx2` (231 B AVX2 SIMD) directly from decoded AVX2 instructions! -/
theorem k1Avx2_ct_holds (targetOff : Nat) :
    CalleeLeakageContractHolds k1ScannerInstrDerivedObserver
      (k1Avx2InclusiveCallee targetOff).callee byteClassScannerLeakContract := by
  refine ⟨rfl, fun c1 c2 hpub => ?_⟩
  have hrsp : c1.rsp0 = c2.rsp0 := hpub.1
  have hret : c1.retAddr = c2.retAddr := hpub.2.1
  have hrdi : c1.rdi = c2.rdi := hpub.2.2.1 0 (by decide) rfl
  have hrsi : c1.rsi = c2.rsi := hpub.2.2.1 1 (by decide) rfl
  have hrdx : c1.rdx = c2.rdx := hpub.2.2.1 2 (by decide) rfl
  apply congrArg k1ScannerInstrDerivedObserver.observeTrace
  dsimp only [k1ScannerInstrDerivedObserver, mkFullCtObserver, k1Avx2InclusiveCallee,
    X86_64InclusiveAccounting.k1Avx2InclusiveCallee]
  rw [k1ScannerTraceOfDecode_avx2 _ _ _ _ _ _ _ k1Avx2_memDecode_none X86_64Avx2Sem.decodeAvx2Program_k1Avx2Bytes,
      k1ScannerTraceOfDecode_avx2 _ _ _ _ _ _ _ k1Avx2_memDecode_none X86_64Avx2Sem.decodeAvx2Program_k1Avx2Bytes,
      hrsp, hret, hrdi, hrsi, hrdx]
  exact checkK1Avx2ProgCt_sound k1Avx2_ct_checked targetOff c2.retAddr _ 0 _ _
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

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
    codeBytesCap     := 65536
    leakagePolicy    := byteClassScannerLeakContract
  }
  witness := {
    callee           := k1BaseInclusiveCallee targetOff
    observer         := k1ScannerInstrDerivedObserver
    contractIdEq     := rfl
    stackLe          := Nat.le_refl 8
    codeLenLe        := by
      change X86_64LoopInv.k1BaseBytes.length ≤ 65536
      decide +kernel
    codeCapLt        := show 65536 < 2 ^ 30 by decide
    codeNonEmpty     := by
      intro h; have hlen : X86_64LoopInv.k1BaseBytes.length = 0 := congrArg List.length h
      have hpos : 0 < X86_64LoopInv.k1BaseBytes.length := by decide +kernel
      omega
    boundPointwiseLe := fun _ _ _ _ _ => Nat.le_refl _
    boundMemIndep    := fun _ _ _ _ _ _ => rfl
    inclusiveSound   := k1Base_inclusive_interface targetOff
    obsFullPc        := rfl
    obsFullBr        := rfl
    obsFullMem       := rfl
    obsFullCall      := rfl
    leakageSound     := k1Base_ct_holds targetOff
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
    codeBytesCap     := 65536
    leakagePolicy    := byteClassScannerLeakContract
  }
  witness := {
    callee           := k1FastInclusiveCallee targetOff
    observer         := k1ScannerInstrDerivedObserver
    contractIdEq     := rfl
    stackLe          := Nat.le_refl 8
    codeLenLe        := by
      change X86_64LoopInv.k1FastBytes.length ≤ 65536
      decide +kernel
    codeCapLt        := show 65536 < 2 ^ 30 by decide
    codeNonEmpty     := by
      intro h; have hlen : X86_64LoopInv.k1FastBytes.length = 0 := congrArg List.length h
      have hpos : 0 < X86_64LoopInv.k1FastBytes.length := by decide +kernel
      omega
    boundPointwiseLe := fun _ _ _ _ _ => Nat.le_refl _
    boundMemIndep    := fun _ _ _ _ _ _ => rfl
    inclusiveSound   := k1Fast_inclusive_interface targetOff
    obsFullPc        := rfl
    obsFullBr        := rfl
    obsFullMem       := rfl
    obsFullCall      := rfl
    leakageSound     := k1Fast_ct_holds targetOff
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
    codeBytesCap     := 65536
    leakagePolicy    := byteClassScannerLeakContract
  }
  witness := {
    callee           := k1Avx2InclusiveCallee targetOff
    observer         := k1ScannerInstrDerivedObserver
    contractIdEq     := rfl
    stackLe          := Nat.le_refl 8
    codeLenLe        := by
      change X86_64Avx2Sem.k1Avx2Bytes.length ≤ 65536
      decide +kernel
    codeCapLt        := show 65536 < 2 ^ 30 by decide
    codeNonEmpty     := by
      intro h; have hlen : X86_64Avx2Sem.k1Avx2Bytes.length = 0 := congrArg List.length h
      have hpos : 0 < X86_64Avx2Sem.k1Avx2Bytes.length := by decide +kernel
      omega
    boundPointwiseLe := fun _ _ _ _ _ => Nat.le_refl _
    boundMemIndep    := fun _ _ _ _ _ _ => rfl
    inclusiveSound   := k1Avx2_inclusive_interface targetOff
    obsFullPc        := rfl
    obsFullBr        := rfl
    obsFullMem       := rfl
    obsFullCall      := rfl
    leakageSound     := k1Avx2_ct_holds targetOff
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
  targetOff    := 128
  contract     := (midCksumInclusiveCallee 128).callee.contract
  maxStack     := 16
  maxCodeBytes := 65664
  leakageReq   := outerCksumCalleeLeakContract
  boundFn      := (midCksumInclusiveCallee 128).inclusiveBoundFn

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

/-! ### 6.4 Generic Verified 3-Arg x86-64 `DagCallerModule` Factory, Real Depth-2
        `outerCksum -> midCksum -> rfc1071_cksum_u8` & Real Depth-2
        `scannerOuter -> scannerMid -> {k1Base, k1Fast, k1Avx2}` Zero-Reproof Swap -/

/-- Exact 32-byte x86-64 caller machine-code prefix shared verbatim by all verified 3-arg regalloc
wrappers (`midCksum`, `outerCksum`, `scannerMid`, `scannerOuter`). -/
def wrapperCallerPrefix32 : List UInt8 :=
  NobleWholeProtocolCryptoByteProof.encodeLinkedProg NobleE2ESpecToBytes.outerCksumInsts

private theorem wrapperCallerPrefix32_nonempty : wrapperCallerPrefix32 ≠ [] := by
  intro h; have hlen : wrapperCallerPrefix32.length = 0 := congrArg List.length h
  have hpos : 0 < wrapperCallerPrefix32.length := by decide
  omega

/-- Instruction-derived execution logger for ANY 1-call 3-arg regalloc wrapper (`midCksum`,
`outerCksum`, `scannerMid`, `scannerOuter`): decodes and steps the actual 32-byte x86-64 caller
prefix (`decodeLinkedAt` + `instLeakEvents` + `stepRANonCall`), and at `.callRel32` splices the
child's own `childObs.calleeTrace ic.callee childInit` shifted by `baseOff`! -/
def execWrapperLoggedLoop (baseOff : Nat) (code : List UInt8) (readable : List MemRange)
    (ic : InclusiveCallee) (childObs : ObserverModel) :
    Nat → RALinkedState → List CtLeakEvent
  | 0, _ => []
  | fuel + 1, st =>
      if st.halted then []
      else
        match decodeLinkedAt code st.pc with
        | none => []
        | some (inst, nextPc) =>
            let evs := (NobleCtLeakageByteSem.instLeakEvents inst st).map (shiftCtLeakEvent baseOff)
            match inst with
            | .callRel32 rel32 =>
                match applyRel32 nextPc rel32 with
                | none => evs
                | some _ =>
                    let childRsp0 := st.regs .rsp - 8#64
                    let memPushed := writeMem64Le st.mem childRsp0 (BitVec.ofNat 64 nextPc)
                    let childInit : MemAbiInitState := {
                      rdi := st.regs .rdi, rsi := st.regs .rsi, rdx := st.regs .rdx, rcx := st.regs .rcx,
                      rax0 := st.regs .rax, rbx0 := st.regs .rbx, rbp0 := st.regs .rbp,
                      r8_0 := st.regs .r8, r9_0 := st.regs .r9, r10_0 := st.regs .r10, r11_0 := st.regs .r11,
                      r12_0 := st.regs .r12, r13_0 := st.regs .r13, r14_0 := st.regs .r14, r15_0 := st.regs .r15,
                      zf0 := st.flags.zf, sf0 := st.flags.sf, of0 := st.flags.of_, cf0 := st.flags.cf,
                      rsp0 := childRsp0, retAddr := BitVec.ofNat 64 nextPc,
                      mem0 := memPushed, readable := readable }
                    let cTr := (childObs.calleeTrace ic.callee childInit).map (shiftCtLeakEvent baseOff)
                    let st' : RALinkedState := {
                      st with
                      regs := fun r =>
                        match r with
                        | .rsp => st.regs .rsp
                        | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => st.regs r
                        | _ => 0#64
                      pc := nextPc
                      callCount := st.callCount + 1 }
                    evs ++ cTr ++ execWrapperLoggedLoop baseOff code readable ic childObs fuel st'
            | _ =>
                match stepRANonCall readable [] inst st nextPc with
                | none => evs
                | some st' => evs ++ execWrapperLoggedLoop baseOff code readable ic childObs fuel st'

/-- Instruction-derived full `ObserverModel` lifted through ANY 1-call 3-arg regalloc wrapper. -/
def mkWrapperLiftedObserver (ic : InclusiveCallee) (childObs : ObserverModel) (stackLim : Nat) :
    ObserverModel :=
  mkFullCtObserver fun lc cInit =>
    execWrapperLoggedLoop lc.targetOff lc.calleeBytes cInit.readable ic childObs 12
      (mkInitialRAState cInit stackLim cInit.mem0)

private theorem wrapper_decode_from_prefix {image : List UInt8}
    (htake : image.take 32 = wrapperCallerPrefix32)
    (pc : Nat) (inst : X86_64RegAllocLinkedSem.LinkedX86Inst)
    (hwf : X86_64RegAllocLinkedSem.wfLinkedInst inst)
    (hlen : pc + (X86_64RegAllocLinkedSem.encodeLinkedInst inst).length ≤ 32)
    (hb : hasBytesAt wrapperCallerPrefix32 pc (X86_64RegAllocLinkedSem.encodeLinkedInst inst)) :
    decodeLinkedAt image pc = some (inst, pc + (X86_64RegAllocLinkedSem.encodeLinkedInst inst).length) := by
  have hplen : wrapperCallerPrefix32.length = 32 := by decide
  have hba : hasBytesAt image pc (X86_64RegAllocLinkedSem.encodeLinkedInst inst) := by
    unfold hasBytesAt at hb ⊢
    have hsplit : image = wrapperCallerPrefix32 ++ image.drop 32 := by
      rw [← htake]; exact (List.take_append_drop 32 _).symm
    conv => lhs; rw [hsplit]
    rw [List.drop_append_of_le_length (by omega), hb, List.append_assoc]
    congr 1
    conv => rhs; rw [hsplit]
    rw [List.drop_append_of_le_length (by omega)]
  exact X86_64RegAllocLinkedSem.decodeLinkedAt_of_hasBytesAt image pc inst hwf hba

private theorem wrapper_lifted_observer_holds
    {image : List UInt8} {ic : InclusiveCallee} {childObs : ObserverModel}
    {leak : CalleeLeakageContract} {selfLc : RALinkedCallee} {stackLim : Nat}
    (hbytes : selfLc.calleeBytes = image)
    (htake : image.take 32 = wrapperCallerPrefix32)
    (hName : leak.observerModelName = fullCtObserverName)
    (hArity : leak.arity = 3)
    (hExtra : leak.extraPubMemEq = fun s1 s2 => s1.readable = s2.readable)
    (hObsPc : childObs.observeFetchPc = true)
    (hObsBr : childObs.observeBranch = true)
    (hObsMem : childObs.observeMemAddr = true)
    (hChildLeak : CalleeLeakageContractHolds childObs ic.callee leak) :
    CalleeLeakageContractHolds (mkWrapperLiftedObserver ic childObs stackLim) selfLc leak := by
  refine ⟨hName.symm, fun c1 c2 hpub => ?_⟩
  have hrsp : c1.rsp0 = c2.rsp0 := hpub.1
  have hread : c1.readable = c2.readable := by
    have hmem := hpub.2.2.2; rw [hExtra] at hmem; exact hmem
  have hd0  : decodeLinkedAt image 0  = some (.base (.pushReg .rbx), 1) :=
    wrapper_decode_from_prefix htake 0  (.base (.pushReg .rbx)) trivial (by decide) rfl
  have hd1  : decodeLinkedAt image 1  = some (.base (.movRR .r8 .rdi), 4) :=
    wrapper_decode_from_prefix htake 1  (.base (.movRR .r8 .rdi)) trivial (by decide) rfl
  have hd4  : decodeLinkedAt image 4  = some (.base (.movRR .r9 .rsi), 7) :=
    wrapper_decode_from_prefix htake 4  (.base (.movRR .r9 .rsi)) trivial (by decide) rfl
  have hd7  : decodeLinkedAt image 7  = some (.base (.movRR .r10 .rdx), 10) :=
    wrapper_decode_from_prefix htake 7  (.base (.movRR .r10 .rdx)) trivial (by decide) rfl
  have hd10 : decodeLinkedAt image 10 = some (.base (.movRR .rdi .r8), 13) :=
    wrapper_decode_from_prefix htake 10 (.base (.movRR .rdi .r8)) trivial (by decide) rfl
  have hd13 : decodeLinkedAt image 13 = some (.base (.movRR .rsi .r9), 16) :=
    wrapper_decode_from_prefix htake 13 (.base (.movRR .rsi .r9)) trivial (by decide) rfl
  have hd16 : decodeLinkedAt image 16 = some (.base (.movRR .rdx .r10), 19) :=
    wrapper_decode_from_prefix htake 16 (.base (.movRR .rdx .r10)) trivial (by decide) rfl
  have hd19 : decodeLinkedAt image 19 = some (.callRel32 (BitVec.ofNat 32 (128 - 24)), 24) :=
    wrapper_decode_from_prefix htake 19 (.callRel32 (BitVec.ofNat 32 (128 - 24))) trivial (by decide) rfl
  have hd24 : decodeLinkedAt image 24 = some (.base (.movRR .r11 .rax), 27) :=
    wrapper_decode_from_prefix htake 24 (.base (.movRR .r11 .rax)) trivial (by decide) rfl
  have hd27 : decodeLinkedAt image 27 = some (.base (.movRR .rax .r11), 30) :=
    wrapper_decode_from_prefix htake 27 (.base (.movRR .rax .r11)) trivial (by decide) rfl
  have hd30 : decodeLinkedAt image 30 = some (.base (.popReg .rbx), 31) :=
    wrapper_decode_from_prefix htake 30 (.base (.popReg .rbx)) trivial (by decide) rfl
  have hd31 : decodeLinkedAt image 31 = some (.base .ret, 32) :=
    wrapper_decode_from_prefix htake 31 (.base .ret) trivial (by decide) rfl
  have hrel128 : applyRel32 24 (BitVec.ofNat 32 (128 - 24)) = some 128 := by decide
  apply congrArg (mkWrapperLiftedObserver ic childObs stackLim).observeTrace
  simp only [mkWrapperLiftedObserver, mkFullCtObserver, hbytes]
  rw [hread]
  have hChildEq :
      ∀ (s1 s2 : RALinkedState),
        s1.regs .rdi = c1.rdi → s1.regs .rsi = c1.rsi → s1.regs .rdx = c1.rdx → s1.regs .rsp = c1.rsp0 - 8#64 →
        s2.regs .rdi = c2.rdi → s2.regs .rsi = c2.rsi → s2.regs .rdx = c2.rdx → s2.regs .rsp = c2.rsp0 - 8#64 →
        childObs.calleeTrace ic.callee {
          rdi := s1.regs .rdi, rsi := s1.regs .rsi, rdx := s1.regs .rdx, rcx := s1.regs .rcx,
          rax0 := s1.regs .rax, rbx0 := s1.regs .rbx, rbp0 := s1.regs .rbp,
          r8_0 := s1.regs .r8, r9_0 := s1.regs .r9, r10_0 := s1.regs .r10, r11_0 := s1.regs .r11,
          r12_0 := s1.regs .r12, r13_0 := s1.regs .r13, r14_0 := s1.regs .r14, r15_0 := s1.regs .r15,
          zf0 := s1.flags.zf, sf0 := s1.flags.sf, of0 := s1.flags.of_, cf0 := s1.flags.cf,
          rsp0 := s1.regs .rsp - 8#64, retAddr := BitVec.ofNat 64 24,
          mem0 := writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 24), readable := c2.readable } =
        childObs.calleeTrace ic.callee {
          rdi := s2.regs .rdi, rsi := s2.regs .rsi, rdx := s2.regs .rdx, rcx := s2.regs .rcx,
          rax0 := s2.regs .rax, rbx0 := s2.regs .rbx, rbp0 := s2.regs .rbp,
          r8_0 := s2.regs .r8, r9_0 := s2.regs .r9, r10_0 := s2.regs .r10, r11_0 := s2.regs .r11,
          r12_0 := s2.regs .r12, r13_0 := s2.regs .r13, r14_0 := s2.regs .r14, r15_0 := s2.regs .r15,
          zf0 := s2.flags.zf, sf0 := s2.flags.sf, of0 := s2.flags.of_, cf0 := s2.flags.cf,
          rsp0 := s2.regs .rsp - 8#64, retAddr := BitVec.ofNat 64 24,
          mem0 := writeMem64Le s2.mem (s2.regs .rsp - 8#64) (BitVec.ofNat 64 24), readable := c2.readable } := by
    intro s1 s2 h1i h1s h1d h1p h2i h2s h2d h2p
    have hChildPub : leak.pubEq
        { rdi := s1.regs .rdi, rsi := s1.regs .rsi, rdx := s1.regs .rdx, rcx := s1.regs .rcx,
          rax0 := s1.regs .rax, rbx0 := s1.regs .rbx, rbp0 := s1.regs .rbp,
          r8_0 := s1.regs .r8, r9_0 := s1.regs .r9, r10_0 := s1.regs .r10, r11_0 := s1.regs .r11,
          r12_0 := s1.regs .r12, r13_0 := s1.regs .r13, r14_0 := s1.regs .r14, r15_0 := s1.regs .r15,
          zf0 := s1.flags.zf, sf0 := s1.flags.sf, of0 := s1.flags.of_, cf0 := s1.flags.cf,
          rsp0 := s1.regs .rsp - 8#64, retAddr := BitVec.ofNat 64 24,
          mem0 := writeMem64Le s1.mem (s1.regs .rsp - 8#64) (BitVec.ofNat 64 24), readable := c2.readable }
        { rdi := s2.regs .rdi, rsi := s2.regs .rsi, rdx := s2.regs .rdx, rcx := s2.regs .rcx,
          rax0 := s2.regs .rax, rbx0 := s2.regs .rbx, rbp0 := s2.regs .rbp,
          r8_0 := s2.regs .r8, r9_0 := s2.regs .r9, r10_0 := s2.regs .r10, r11_0 := s2.regs .r11,
          r12_0 := s2.regs .r12, r13_0 := s2.regs .r13, r14_0 := s2.regs .r14, r15_0 := s2.regs .r15,
          zf0 := s2.flags.zf, sf0 := s2.flags.sf, of0 := s2.flags.of_, cf0 := s2.flags.cf,
          rsp0 := s2.regs .rsp - 8#64, retAddr := BitVec.ofNat 64 24,
          mem0 := writeMem64Le s2.mem (s2.regs .rsp - 8#64) (BitVec.ofNat 64 24), readable := c2.readable } := by
      refine ⟨by rw [h1p, h2p, hrsp], rfl, fun i hi hp => ?_, by rw [hExtra]⟩
      have harg := hpub.2.2.1 i hi hp
      rw [hArity] at hi
      have hlt : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hlt with rfl | rfl | rfl
      · simpa [NobleLeakageContract.abiArgAt, h1i, h2i] using harg
      · simpa [NobleLeakageContract.abiArgAt, h1s, h2s] using harg
      · simpa [NobleLeakageContract.abiArgAt, h1d, h2d] using harg
    have hobsEq := hChildLeak.2 _ _ hChildPub
    rw [NobleLeakageContract.observeTrace_full_eq_id childObs hObsPc hObsBr hObsMem,
        NobleLeakageContract.observeTrace_full_eq_id childObs hObsPc hObsBr hObsMem] at hobsEq
    exact hobsEq
  have hStepMov : ∀ (fuel : Nat) (dst src : Gpr) (p q : Nat) (s1 s2 : RALinkedState),
      s1.halted = false → s2.halted = false → s1.pc = p → s2.pc = p →
      (dst == .rsp) = false →
      decodeLinkedAt image p = some (.base (.movRR dst src), q) →
      (∀ t1 t2 : RALinkedState,
        t1.halted = false → t2.halted = false → t1.pc = q → t2.pc = q →
        (∀ r, t1.regs r = if r == dst then s1.regs src else s1.regs r) →
        (∀ r, t2.regs r = if r == dst then s2.regs src else s2.regs r) →
        t1.stackDepth = s1.stackDepth → t2.stackDepth = s2.stackDepth →
        execWrapperLoggedLoop selfLc.targetOff image c2.readable ic childObs fuel t1 =
          execWrapperLoggedLoop selfLc.targetOff image c2.readable ic childObs fuel t2) →
      execWrapperLoggedLoop selfLc.targetOff image c2.readable ic childObs (fuel + 1) s1 =
        execWrapperLoggedLoop selfLc.targetOff image c2.readable ic childObs (fuel + 1) s2 := by
    intro fuel dst src p q s1 s2 hr1 hr2 hp1 hp2 hdst hdec hcont
    unfold execWrapperLoggedLoop
    rw [hr1, hr2, hp1, hp2, hdec]
    simp only [Bool.false_eq_true, ↓reduceIte, stepRANonCall, hdst,
      NobleCtLeakageByteSem.instLeakEvents, hp1, hp2]
    exact congrArg _ (hcont _ _ hr1 hr2 rfl rfl (fun _ => rfl) (fun _ => rfl) rfl rfl)
  -- Step 0: push rbx (pc 0 -> 1)
  have hTail24 : ∀ (s1 s2 : RALinkedState),
      s1.halted = false → s2.halted = false → s1.pc = 24 → s2.pc = 24 →
      s1.regs .rsp = s2.regs .rsp → s1.stackDepth = 8 → s2.stackDepth = 8 →
      execWrapperLoggedLoop selfLc.targetOff image c2.readable ic childObs 4 s1 =
        execWrapperLoggedLoop selfLc.targetOff image c2.readable ic childObs 4 s2 := by
    intro s1 s2 hr1 hr2 hp1 hp2 hsp hd1s hd2s
    refine hStepMov 3 .r11 .rax 24 27 s1 s2 hr1 hr2 hp1 hp2 rfl hd24 fun s1' s2' hr1' hr2' hp1' hp2' rg1 rg2 sd1 sd2 => ?_
    refine hStepMov 2 .rax .r11 27 30 s1' s2' hr1' hr2' hp1' hp2' rfl hd27 fun s1'' s2'' hr1'' hr2'' hp1'' hp2'' rg1' rg2' sd1' sd2' => ?_
    have hsp'' : s1''.regs .rsp = s2''.regs .rsp := by
      simp only [rg1', rg2', rg1, rg2, beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact hsp
    have hsd1'' : s1''.stackDepth = 8 := sd1'.trans (sd1.trans hd1s)
    have hsd2'' : s2''.stackDepth = 8 := sd2'.trans (sd2.trans hd2s)
    unfold execWrapperLoggedLoop
    rw [hr1'', hr2'', hp1'', hp2'', hd30]
    simp only [Bool.false_eq_true, ↓reduceIte, stepRANonCall, hsd1'', hsd2'',
      show (8 : Nat) ≤ 8 by decide, NobleCtLeakageByteSem.instLeakEvents, hp1'', hp2'', hsp'']
    congr 1
    unfold execWrapperLoggedLoop
    simp only [Bool.false_eq_true, ↓reduceIte, hr1'', hr2'', hd31, stepRANonCall,
      NobleCtLeakageByteSem.instLeakEvents, X86_64RegAllocSem.updateReg, beq_iff_eq,
      reduceCtorEq]
    rfl
  have hMid : ∀ (s1 s2 : RALinkedState),
      s1.halted = false → s2.halted = false → s1.pc = 1 → s2.pc = 1 →
      s1.regs .rdi = c1.rdi → s1.regs .rsi = c1.rsi → s1.regs .rdx = c1.rdx → s1.regs .rsp = c1.rsp0 - 8#64 →
      s2.regs .rdi = c2.rdi → s2.regs .rsi = c2.rsi → s2.regs .rdx = c2.rdx → s2.regs .rsp = c2.rsp0 - 8#64 →
      s1.stackDepth = 8 → s2.stackDepth = 8 →
      execWrapperLoggedLoop selfLc.targetOff image c2.readable ic childObs 11 s1 =
        execWrapperLoggedLoop selfLc.targetOff image c2.readable ic childObs 11 s2 := by
    intro a1 a2 hr1 hr2 hp1 hp2 a1i a1s a1d a1p a2i a2s a2d a2p ad1 ad2
    refine hStepMov 10 .r8 .rdi 1 4 a1 a2 hr1 hr2 hp1 hp2 rfl hd1 fun b1 b2 br1 br2 bp1 bp2 bg1 bg2 bd1 bd2 => ?_
    refine hStepMov 9 .r9 .rsi 4 7 b1 b2 br1 br2 bp1 bp2 rfl hd4 fun d1 d2 dr1 dr2 dp1 dp2 dg1 dg2 dd1 dd2 => ?_
    refine hStepMov 8 .r10 .rdx 7 10 d1 d2 dr1 dr2 dp1 dp2 rfl hd7 fun e1 e2 er1 er2 ep1 ep2 eg1 eg2 ed1 ed2 => ?_
    refine hStepMov 7 .rdi .r8 10 13 e1 e2 er1 er2 ep1 ep2 rfl hd10 fun f1 f2 fr1 fr2 fp1 fp2 fg1 fg2 fd1 fd2 => ?_
    refine hStepMov 6 .rsi .r9 13 16 f1 f2 fr1 fr2 fp1 fp2 rfl hd13 fun g1 g2 gr1 gr2 gp1 gp2 gg1 gg2 gd1 gd2 => ?_
    refine hStepMov 5 .rdx .r10 16 19 g1 g2 gr1 gr2 gp1 gp2 rfl hd16 fun k1 k2 kr1 kr2 kp1 kp2 kg1 kg2 kd1 kd2 => ?_
    have k1i : k1.regs .rdi = c1.rdi := by simp only [kg1, gg1, fg1, eg1, dg1, bg1, beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact a1i
    have k1s : k1.regs .rsi = c1.rsi := by simp only [kg1, gg1, fg1, eg1, dg1, bg1, beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact a1s
    have k1d : k1.regs .rdx = c1.rdx := by simp only [kg1, gg1, fg1, eg1, dg1, bg1, beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact a1d
    have k1p : k1.regs .rsp = c1.rsp0 - 8#64 := by simp only [kg1, gg1, fg1, eg1, dg1, bg1, beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact a1p
    have k2i : k2.regs .rdi = c2.rdi := by simp only [kg2, gg2, fg2, eg2, dg2, bg2, beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact a2i
    have k2s : k2.regs .rsi = c2.rsi := by simp only [kg2, gg2, fg2, eg2, dg2, bg2, beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact a2s
    have k2d : k2.regs .rdx = c2.rdx := by simp only [kg2, gg2, fg2, eg2, dg2, bg2, beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact a2d
    have k2p : k2.regs .rsp = c2.rsp0 - 8#64 := by simp only [kg2, gg2, fg2, eg2, dg2, bg2, beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact a2p
    have k1sd : k1.stackDepth = 8 := by rw [kd1, gd1, fd1, ed1, dd1, bd1, ad1]
    have k2sd : k2.stackDepth = 8 := by rw [kd2, gd2, fd2, ed2, dd2, bd2, ad2]
    have hc := hChildEq k1 k2 k1i k1s k1d k1p k2i k2s k2d k2p
    unfold execWrapperLoggedLoop
    rw [kr1, kr2, kp1, kp2, hd19]
    simp only [Bool.false_eq_true, ↓reduceIte, hrel128, NobleCtLeakageByteSem.instLeakEvents, kp1, kp2]
    rw [hc]
    simp only [k1p, k2p, hrsp]
    congr 1
    exact hTail24 _ _ rfl rfl rfl rfl rfl k1sd k2sd
  unfold execWrapperLoggedLoop
  simp only [mkInitialRAState, X86_64RegAllocLinkedSem.initRegVal, Bool.false_eq_true, ↓reduceIte,
    hd0, stepRANonCall, NobleCtLeakageByteSem.instLeakEvents, hrsp]
  congr 1
  exact hMid _ _ rfl rfl rfl rfl rfl rfl rfl (by simp [hrsp]) rfl rfl rfl rfl rfl rfl

/-- Reusable deterministic inclusive step/fuel bridge for ANY validated 1-call 3-arg wrapper:
connects `ExecRALinkedInclusive` to `X86_64InclusiveAccounting.runRALinkedInclusiveDet` and proves
full `InclusiveCalleeInterface` for `mkRegAllocCallee` + `execRALinkedInclusiveInsnsFn`! -/
private theorem runRALinkedInclusiveDet_fuel_det_local
    {image : List UInt8} {callees : List InclusiveCallee}
    {hiface : ∀ ic ∈ callees, InclusiveCalleeInterface ic}
    {readable writable : List MemRange} {havoc : RAHavoc} :
    ∀ (f1 f2 : Nat) (st : RALinkedState) (acc : Nat) (p1 p2 : RALinkedState × Nat),
      X86_64InclusiveAccounting.runRALinkedInclusiveDet image callees hiface readable writable havoc f1 st acc = some p1 →
      X86_64InclusiveAccounting.runRALinkedInclusiveDet image callees hiface readable writable havoc f2 st acc = some p2 →
      p1 = p2 := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 st acc p1 p2 h1 h2
    simp only [X86_64InclusiveAccounting.runRALinkedInclusiveDet] at h1
    cases hh : st.halted with
    | false => rw [hh] at h1; simp at h1
    | true =>
      rw [hh] at h1; simp only [↓reduceIte, Option.some.injEq] at h1; subst h1
      cases f2 <;> (simp [X86_64InclusiveAccounting.runRALinkedInclusiveDet, hh] at h2; exact h2)
  | succ f1 ih =>
    intro f2 st acc p1 p2 h1 h2
    cases hh : st.halted with
    | true =>
      simp only [X86_64InclusiveAccounting.runRALinkedInclusiveDet, hh, ↓reduceIte, Option.some.injEq] at h1; subst h1
      cases f2 <;> (simp [X86_64InclusiveAccounting.runRALinkedInclusiveDet, hh] at h2; exact h2)
    | false =>
      simp only [X86_64InclusiveAccounting.runRALinkedInclusiveDet, hh, Bool.false_eq_true, ↓reduceIte] at h1
      cases f2 with
      | zero => simp [X86_64InclusiveAccounting.runRALinkedInclusiveDet, hh] at h2
      | succ f2 =>
        simp only [X86_64InclusiveAccounting.runRALinkedInclusiveDet, hh, Bool.false_eq_true, ↓reduceIte] at h2
        cases hstep : X86_64InclusiveAccounting.stepRALinkedInclusiveDet image callees hiface readable writable havoc st with
        | none => rw [hstep] at h1; cases h1
        | some pair =>
          rcases pair with ⟨st', cost⟩
          rw [hstep] at h1 h2
          exact ih f2 st' (acc + cost) p1 p2 h1 h2

private theorem runRALinkedInclusiveDet_fuel_mono_local
    {image : List UInt8} {callees : List InclusiveCallee}
    {hiface : ∀ ic ∈ callees, InclusiveCalleeInterface ic}
    {readable writable : List MemRange} {havoc : RAHavoc} :
    ∀ (f1 f2 : Nat) (st : RALinkedState) (acc : Nat) (res : RALinkedState × Nat),
      f1 ≤ f2 →
      X86_64InclusiveAccounting.runRALinkedInclusiveDet image callees hiface readable writable havoc f1 st acc = some res →
      X86_64InclusiveAccounting.runRALinkedInclusiveDet image callees hiface readable writable havoc f2 st acc = some res := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 st acc res _ h1
    simp only [X86_64InclusiveAccounting.runRALinkedInclusiveDet] at h1
    cases hh : st.halted with
    | false => rw [hh] at h1; simp at h1
    | true =>
      rw [hh] at h1; simp only [↓reduceIte, Option.some.injEq] at h1; subst h1
      cases f2 <;> simp [X86_64InclusiveAccounting.runRALinkedInclusiveDet, hh]
  | succ f1 ih =>
    intro f2 st acc res hle h1
    cases f2 with
    | zero => omega
    | succ f2 =>
      simp only [X86_64InclusiveAccounting.runRALinkedInclusiveDet] at h1 ⊢
      cases hh : st.halted with
      | true => simpa [hh] using h1
      | false =>
        simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        cases hsd : X86_64InclusiveAccounting.stepRALinkedInclusiveDet image callees hiface readable writable havoc st with
        | none => rw [hsd] at h1; cases h1
        | some p =>
          rcases p with ⟨st', cost⟩
          rw [hsd] at h1; dsimp only at h1 ⊢
          exact ih f2 st' (acc + cost) res (by omega) h1

private theorem execRALinkedInclusive_singleton_to_runDet_local
    {image : List UInt8} {ic0 : InclusiveCallee}
    (hiface : ∀ ic ∈ ([ic0] : List InclusiveCallee), InclusiveCalleeInterface ic)
    {readable writable : List MemRange} {havoc : RAHavoc}
    {outerSteps totalInsns nonCallInsns : Nat} {callSites : List ExecutedCallSite}
    {s0 s1 : RALinkedState}
    (hex : ExecRALinkedInclusive image [ic0] readable writable havoc
      outerSteps totalInsns nonCallInsns callSites s0 s1)
    (hhalt : s1.halted = true) :
    ∀ acc : Nat,
      X86_64InclusiveAccounting.runRALinkedInclusiveDet image [ic0] hiface readable writable havoc
        outerSteps s0 acc = some (s1, acc + totalInsns) := by
  have hstepEq : ∀ {a b stepInsns stepNonCall stepSites},
      StepRALinkedInclusive image [ic0] readable writable havoc a b stepInsns stepNonCall stepSites →
      a.halted = false ∧
      X86_64InclusiveAccounting.stepRALinkedInclusiveDet image [ic0] hiface readable writable havoc a =
        some (b, stepInsns) := by
    intro a b stepInsns stepNonCall stepSites hs
    open Classical in
    cases hs with
    | nonCall _ inst nextPc hrun hdec hns =>
      refine ⟨hrun, ?_⟩
      unfold X86_64InclusiveAccounting.stepRALinkedInclusiveDet
      rw [hrun]; simp only [Bool.false_eq_true, ↓reduceIte, hdec]
      cases inst with
      | callRel32 _ => simp [stepRANonCall] at hns
      | base _ | loadMemSub _ _ _ _ | storeMemSub _ _ _ _ | bswap16Reg _ | bswap32Reg _ | bswap64Reg _
      | loadSpillNeg128 _ | storeSpillNeg128 _ | loadSpill32 _ _ | storeSpill32 _ _ =>
        simp [hns]
    | callRel32 rel32 nextPc targetOff ic fuel childPeak childInsns cPost
        hrun hdec halign htgt hmemIc hoff hbytes hchildDisj hchildPre hcallExec =>
      refine ⟨hrun, ?_⟩
      unfold X86_64InclusiveAccounting.stepRALinkedInclusiveDet
      rw [hrun]; simp only [Bool.false_eq_true, ↓reduceIte, hdec]
      have hexW : ∃ (targetOff' : Nat) (ic' : InclusiveCallee),
          applyRel32 nextPc rel32 = some targetOff' ∧
          ic' ∈ ([ic0] : List InclusiveCallee) ∧ ic'.callee.targetOff = targetOff' ∧
          hasBytesAt image targetOff' ic'.callee.calleeBytes ∧
          (a.regs .rsp).toNat % 16 = 0 ∧
          StackMemDisjoint (a.regs .rsp - 8#64) ic'.callee.contract.calleeStackBytes readable writable ∧
          ic'.callee.contract.precond (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
            (writeMem64Le a.mem (a.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) readable writable :=
        ⟨targetOff, ic, htgt, hmemIc, hoff, hbytes, halign, hchildDisj, hchildPre⟩
      simp only [dite_eq_left_of_eq_true (eq_true hexW)]
      have hicEq : Classical.choose (Classical.choose_spec hexW) = ic := by
        have h1 := List.mem_singleton.mp (Classical.choose_spec (Classical.choose_spec hexW)).2.1
        have h2 := List.mem_singleton.mp hmemIc
        exact h1.trans h2.symm
      let ic' := Classical.choose (Classical.choose_spec hexW)
      let h2 := Classical.choose_spec (Classical.choose_spec hexW)
      let cInit : MemAbiInitState := {
        rdi := a.regs .rdi, rsi := a.regs .rsi, rdx := a.regs .rdx, rcx := a.regs .rcx,
        rax0 := a.regs .rax, rbx0 := a.regs .rbx, rbp0 := a.regs .rbp,
        r8_0 := a.regs .r8, r9_0 := a.regs .r9, r10_0 := a.regs .r10, r11_0 := a.regs .r11,
        r12_0 := a.regs .r12, r13_0 := a.regs .r13,
        r14_0 := a.regs .r14, r15_0 := a.regs .r15,
        zf0 := a.flags.zf, sf0 := a.flags.sf, of0 := a.flags.of_, cf0 := a.flags.cf,
        rsp0 := a.regs .rsp - 8#64, retAddr := BitVec.ofNat 64 nextPc,
        mem0 := writeMem64Le a.mem (a.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc), readable := readable }
      have halign_c : cInit.rsp0.toNat % 16 = 8 := by
        have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
        have hge : 8 ≤ (a.regs .rsp).toNat ∨ (a.regs .rsp).toNat = 0 := by omega
        rcases hge with hge | h0
        · have hsub : (a.regs .rsp - 8#64).toNat = (a.regs .rsp).toNat - 8 := by
            rw [BitVec.toNat_sub]; omega
          show (a.regs .rsp - 8#64).toNat % 16 = 8; rw [hsub]; omega
        · have hz : a.regs .rsp = 0#64 := BitVec.eq_of_toNat_eq h0
          show (a.regs .rsp - 8#64).toNat % 16 = 8; rw [hz]; decide
      let hr := (hiface ic' h2.2.1).iface.1 cInit writable halign_c h2.2.2.2.2.2.1 h2.2.2.2.2.2.2
      let fuel' := Classical.choose hr
      let hr1 := Classical.choose_spec hr
      let childPeak' := Classical.choose hr1
      let cPost' := Classical.choose (Classical.choose_spec hr1)
      have hspec' := Classical.choose_spec (Classical.choose_spec hr1)
      let hi := (hiface ic' h2.2.1).bound_sound cInit writable fuel' cPost' halign_c
        h2.2.2.2.2.2.1 h2.2.2.2.2.2.2 hspec'.2.2.1
      let childInsns' := Classical.choose hi
      have hiSpec := Classical.choose_spec hi
      have hcPostEq : cPost' = cPost :=
        hspec'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ hspec'.2.2.1 (by simpa [ic', hicEq, cInit] using hcallExec.1)
      have hpeakEq : childPeak' = childPeak :=
        hspec'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _ hspec'.2.2.2.1 (by simpa [ic', hicEq, cInit] using hcallExec.2.1)
      have hinsnsEq : childInsns' = childInsns :=
        (hiface ic' h2.2.1).insns_det cInit writable fuel' fuel childInsns' childInsns hiSpec.1
          (by simpa [ic', hicEq, cInit] using hcallExec.2.2.1)
      simp only [Option.some.injEq]
      change (({
        regs := X86_64RegAllocLinkedSem.applyCallPostRegs cPost' (havoc.callerSaved a.callCount)
        flags := havoc.flags a.callCount
        mem := fun addr =>
          if X86_64RegAllocLinkedSem.inStackRegionB (a.regs .rsp - 8#64) ic'.callee.contract.calleeStackBytes addr
          then havoc.childStack a.callCount addr
          else cPost'.mem addr
        pc := nextPc
        halted := false
        retPc := a.retPc
        stackDepth := a.stackDepth
        peakStack := Nat.max a.peakStack (a.stackDepth + 8 + childPeak')
        callCount := a.callCount + 1 } : RALinkedState), X86_64InclusiveAccounting.callInstructionCost + childInsns') = _
      rw [hcPostEq, hpeakEq, hinsnsEq, show ic' = ic from hicEq]
  induction hex with
  | refl st => intro acc; simp [X86_64InclusiveAccounting.runRALinkedInclusiveDet, hhalt]
  | @step _ _ _ stepInsns _ _ _ _ _ _ hs _ ih =>
    intro acc
    obtain ⟨hrun, hdet⟩ := hstepEq hs
    simp only [X86_64InclusiveAccounting.runRALinkedInclusiveDet, hrun, Bool.false_eq_true, ↓reduceIte, hdet]
    have hrec := ih hhalt (acc + stepInsns)
    simpa [Nat.add_assoc] using hrec

private theorem stepRALinked_singleton_to_stepDet_local
    {image : List UInt8} {lc0 : RALinkedCallee}
    (hiface : ∀ lc ∈ ([lc0] : List RALinkedCallee), CalleeInterfaceHolds lc)
    {readable writable : List MemRange} {havoc : RAHavoc}
    {x y : RALinkedState}
    (hs : X86_64RegAllocLinkedSem.StepRALinked image [lc0] readable writable havoc x y) :
    x.halted = false ∧
    X86_64RegAllocLinkedSem.stepRALinkedDet image [lc0] hiface readable writable havoc x = some y := by
  have hrunX : x.halted = false := by cases hs <;> assumption
  refine ⟨hrunX, ?_⟩
  open Classical in
  cases hs with
  | nonCall _ inst nextPc _ hdec hns =>
    unfold X86_64RegAllocLinkedSem.stepRALinkedDet
    rw [hrunX]; simp only [Bool.false_eq_true, ↓reduceIte, hdec]
    cases inst with
    | callRel32 _ => simp [stepRANonCall] at hns
    | base _ | loadMemSub _ _ _ _ | storeMemSub _ _ _ _ | bswap16Reg _ | bswap32Reg _ | bswap64Reg _
    | loadSpillNeg128 _ | storeSpillNeg128 _ | loadSpill32 _ _ | storeSpill32 _ _ =>
      simp [hns]
  | callRel32 rel32 nextPc targetOff lc fuel childPeak cPost
      _ hdec halign htgt hmemLc hoff hbytes hchildDisj hchildPre hcallExec =>
    unfold X86_64RegAllocLinkedSem.stepRALinkedDet
    rw [hrunX]; simp only [Bool.false_eq_true, ↓reduceIte, hdec]
    have hexW : ∃ (targetOff' : Nat) (lc' : RALinkedCallee),
        applyRel32 nextPc rel32 = some targetOff' ∧
        lc' ∈ ([lc0] : List RALinkedCallee) ∧ lc'.targetOff = targetOff' ∧
        hasBytesAt image targetOff' lc'.calleeBytes ∧
        (x.regs .rsp).toNat % 16 = 0 ∧
        StackMemDisjoint (x.regs .rsp - 8#64) lc'.contract.calleeStackBytes readable writable ∧
        lc'.contract.precond (x.regs .rdi) (x.regs .rsi) (x.regs .rdx) (x.regs .rcx)
          (writeMem64Le x.mem (x.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc)) readable writable :=
      ⟨targetOff, lc, htgt, hmemLc, hoff, hbytes, halign, hchildDisj, hchildPre⟩
    simp only [dite_eq_left_of_eq_true (eq_true hexW)]
    have hlcEq : Classical.choose (Classical.choose_spec hexW) = lc :=
      (List.mem_singleton.mp (Classical.choose_spec (Classical.choose_spec hexW)).2.1).trans
        (List.mem_singleton.mp hmemLc).symm
    let lc' := Classical.choose (Classical.choose_spec hexW)
    let h2 := Classical.choose_spec (Classical.choose_spec hexW)
    let cInit : MemAbiInitState := {
      rdi := x.regs .rdi, rsi := x.regs .rsi, rdx := x.regs .rdx, rcx := x.regs .rcx,
      rax0 := x.regs .rax, rbx0 := x.regs .rbx, rbp0 := x.regs .rbp,
      r8_0 := x.regs .r8, r9_0 := x.regs .r9, r10_0 := x.regs .r10, r11_0 := x.regs .r11,
      r12_0 := x.regs .r12, r13_0 := x.regs .r13,
      r14_0 := x.regs .r14, r15_0 := x.regs .r15,
      zf0 := x.flags.zf, sf0 := x.flags.sf, of0 := x.flags.of_, cf0 := x.flags.cf,
      rsp0 := x.regs .rsp - 8#64, retAddr := BitVec.ofNat 64 nextPc,
      mem0 := writeMem64Le x.mem (x.regs .rsp - 8#64) (BitVec.ofNat 64 nextPc), readable := readable }
    have halign_c : cInit.rsp0.toNat % 16 = 8 := by
      have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
      have hge : 8 ≤ (x.regs .rsp).toNat ∨ (x.regs .rsp).toNat = 0 := by omega
      rcases hge with hge | h0
      · have hsub : (x.regs .rsp - 8#64).toNat = (x.regs .rsp).toNat - 8 := by
          rw [BitVec.toNat_sub]; omega
        show (x.regs .rsp - 8#64).toNat % 16 = 8; rw [hsub]; omega
      · have hz : x.regs .rsp = 0#64 := BitVec.eq_of_toNat_eq h0
        show (x.regs .rsp - 8#64).toNat % 16 = 8; rw [hz]; decide
    let hr := (hiface lc' h2.2.1).1 cInit writable halign_c h2.2.2.2.2.2.1 h2.2.2.2.2.2.2
    let hr1 := Classical.choose_spec hr
    let childPeak' := Classical.choose hr1
    let cPost' := Classical.choose (Classical.choose_spec hr1)
    have hspec' := Classical.choose_spec (Classical.choose_spec hr1)
    have hcPostEq : cPost' = cPost :=
      hspec'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ hspec'.2.2.1 (by simpa [lc', hlcEq, cInit] using hcallExec.1)
    have hpeakEq : childPeak' = childPeak :=
      hspec'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ _ hspec'.2.2.2.1 (by simpa [lc', hlcEq, cInit] using hcallExec.2.1)
    simp only [Option.some.injEq]
    change ({
      regs := X86_64RegAllocLinkedSem.applyCallPostRegs cPost' (havoc.callerSaved x.callCount)
      flags := havoc.flags x.callCount
      mem := fun addr =>
        if X86_64RegAllocLinkedSem.inStackRegionB (x.regs .rsp - 8#64) lc'.contract.calleeStackBytes addr
        then havoc.childStack x.callCount addr
        else cPost'.mem addr
      pc := nextPc
      halted := false
      retPc := x.retPc
      stackDepth := x.stackDepth
      peakStack := Nat.max x.peakStack (x.stackDepth + 8 + childPeak')
      callCount := x.callCount + 1 } : RALinkedState) = _
    rw [hcPostEq, hpeakEq, show lc' = lc from hlcEq]

private theorem execRALinked_singleton_to_runDet_local
    {image : List UInt8} {lc0 : RALinkedCallee}
    (hiface : ∀ lc ∈ ([lc0] : List RALinkedCallee), CalleeInterfaceHolds lc)
    {readable writable : List MemRange} {havoc : RAHavoc} :
    ∀ {k : Nat} {a b : RALinkedState},
      ExecRALinked image [lc0] readable writable havoc k a b →
      b.halted = true →
      X86_64RegAllocLinkedSem.runRALinkedDet image [lc0] hiface readable writable havoc k a = some b := by
  intro k a b hex hb
  induction hex with
  | refl _ => simp [X86_64RegAllocLinkedSem.runRALinkedDet, hb]
  | @step k' x y z hs _ ih =>
    obtain ⟨hrunX, hdetX⟩ := stepRALinked_singleton_to_stepDet_local hiface hs
    simp only [X86_64RegAllocLinkedSem.runRALinkedDet, hrunX, Bool.false_eq_true, ↓reduceIte, hdetX]
    exact ih hb

private theorem runRALinkedDet_fuel_det_local
    {image : List UInt8} {callees : List RALinkedCallee}
    {hiface : ∀ lc ∈ callees, CalleeInterfaceHolds lc}
    {readable writable : List MemRange} {havoc : RAHavoc} :
    ∀ (f1 f2 : Nat) (s s1 s2 : RALinkedState),
      X86_64RegAllocLinkedSem.runRALinkedDet image callees hiface readable writable havoc f1 s = some s1 →
      X86_64RegAllocLinkedSem.runRALinkedDet image callees hiface readable writable havoc f2 s = some s2 →
      s1 = s2 := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 s s1 s2 h1 h2
    simp only [X86_64RegAllocLinkedSem.runRALinkedDet] at h1
    split at h1
    · rename_i hh; cases h1
      cases f2 with
      | zero => simp [X86_64RegAllocLinkedSem.runRALinkedDet, hh] at h2; exact h2
      | succ _ => simp [X86_64RegAllocLinkedSem.runRALinkedDet, hh] at h2; exact h2
    · cases h1
  | succ f1 ih =>
    intro f2 s s1 s2 h1 h2
    simp only [X86_64RegAllocLinkedSem.runRALinkedDet] at h1
    split at h1
    · rename_i hh; cases h1
      cases f2 with
      | zero => simp [X86_64RegAllocLinkedSem.runRALinkedDet, hh] at h2; exact h2
      | succ _ => simp [X86_64RegAllocLinkedSem.runRALinkedDet, hh] at h2; exact h2
    · rename_i hnh
      cases hst : X86_64RegAllocLinkedSem.stepRALinkedDet image callees hiface readable writable havoc s with
      | none => rw [hst] at h1; cases h1
      | some s' =>
        rw [hst] at h1
        cases f2 with
        | zero => simp [X86_64RegAllocLinkedSem.runRALinkedDet, hnh] at h2
        | succ f2 =>
          simp only [X86_64RegAllocLinkedSem.runRALinkedDet, hnh, hst] at h2
          exact ih f2 s' s1 s2 h1 h2

private theorem execRALinked_singleton_fuel_ge_local
    {image : List UInt8} {lc0 : RALinkedCallee}
    (hiface : ∀ lc ∈ ([lc0] : List RALinkedCallee), CalleeInterfaceHolds lc)
    {readable writable : List MemRange} {havoc : RAHavoc} :
    ∀ {k : Nat} {a b : RALinkedState},
      ExecRALinked image [lc0] readable writable havoc k a b →
      b.halted = true →
      ∀ (f : Nat) (q : RALinkedState),
        X86_64RegAllocLinkedSem.runRALinkedDet image [lc0] hiface readable writable havoc f a = some q →
        k ≤ f := by
  intro k a b hex hb
  induction hex with
  | refl _ => intro f _ _; exact Nat.zero_le f
  | @step k' x y z hs _ ih =>
    intro f q hrf
    obtain ⟨hrunX, hdetX⟩ := stepRALinked_singleton_to_stepDet_local hiface hs
    cases f with
    | zero => simp [X86_64RegAllocLinkedSem.runRALinkedDet, hrunX] at hrf
    | succ f' =>
      simp only [X86_64RegAllocLinkedSem.runRALinkedDet, hrunX, Bool.false_eq_true, ↓reduceIte, hdetX] at hrf
      exact Nat.succ_le_succ (ih hb f' q hrf)

/-- Reusable straight-line 12-instruction wrapper structure theorem for ANY image whose `[0..32)`
prefix matches `wrapperCallerPrefix32` and calls a single child `ic` at offset `128`. -/
private theorem generic_wrapper_structure
    {image : List UInt8} (ic : InclusiveCallee)
    (htake : image.take 32 = wrapperCallerPrefix32)
    (hMemIndep : ∀ a0 a1 a2 a3 m1 m2,
      ic.inclusiveBoundFn a0 a1 a2 a3 m1 = ic.inclusiveBoundFn a0 a1 a2 a3 m2)
    {readable writable : List MemRange} {havoc : RAHavoc}
    {outerSteps totalInsns nonCallInsns : Nat} {callSites : List ExecutedCallSite}
    {init : MemAbiInitState} {stackLimit : Nat} {stackMem0 : Mem} {post : RALinkedState}
    (hinc : ExecRALinkedInclusive image [ic] readable writable havoc
      outerSteps totalInsns nonCallInsns callSites
      (mkInitialRAState init stackLimit stackMem0) post)
    (hfin : post.halted = true) :
    outerSteps = 12 ∧
    nonCallInsns = wrapperNonCallInsns ∧
    ∃ cInsns, callSites =
      [ExecutedCallSite.mk 128 cInsns (ic.inclusiveBoundFn init.rdi init.rsi init.rdx init.rcx init.mem0)] := by
  have hd0  : decodeLinkedAt image 0  = some (.base (.pushReg .rbx), 1) :=
    wrapper_decode_from_prefix htake 0  (.base (.pushReg .rbx)) trivial (by decide) rfl
  have hd1  : decodeLinkedAt image 1  = some (.base (.movRR .r8 .rdi), 4) :=
    wrapper_decode_from_prefix htake 1  (.base (.movRR .r8 .rdi)) trivial (by decide) rfl
  have hd4  : decodeLinkedAt image 4  = some (.base (.movRR .r9 .rsi), 7) :=
    wrapper_decode_from_prefix htake 4  (.base (.movRR .r9 .rsi)) trivial (by decide) rfl
  have hd7  : decodeLinkedAt image 7  = some (.base (.movRR .r10 .rdx), 10) :=
    wrapper_decode_from_prefix htake 7  (.base (.movRR .r10 .rdx)) trivial (by decide) rfl
  have hd10 : decodeLinkedAt image 10 = some (.base (.movRR .rdi .r8), 13) :=
    wrapper_decode_from_prefix htake 10 (.base (.movRR .rdi .r8)) trivial (by decide) rfl
  have hd13 : decodeLinkedAt image 13 = some (.base (.movRR .rsi .r9), 16) :=
    wrapper_decode_from_prefix htake 13 (.base (.movRR .rsi .r9)) trivial (by decide) rfl
  have hd16 : decodeLinkedAt image 16 = some (.base (.movRR .rdx .r10), 19) :=
    wrapper_decode_from_prefix htake 16 (.base (.movRR .rdx .r10)) trivial (by decide) rfl
  have hd19 : decodeLinkedAt image 19 = some (.callRel32 (BitVec.ofNat 32 (128 - 24)), 24) :=
    wrapper_decode_from_prefix htake 19 (.callRel32 (BitVec.ofNat 32 (128 - 24))) trivial (by decide) rfl
  have hd24 : decodeLinkedAt image 24 = some (.base (.movRR .r11 .rax), 27) :=
    wrapper_decode_from_prefix htake 24 (.base (.movRR .r11 .rax)) trivial (by decide) rfl
  have hd27 : decodeLinkedAt image 27 = some (.base (.movRR .rax .r11), 30) :=
    wrapper_decode_from_prefix htake 27 (.base (.movRR .rax .r11)) trivial (by decide) rfl
  have hd30 : decodeLinkedAt image 30 = some (.base (.popReg .rbx), 31) :=
    wrapper_decode_from_prefix htake 30 (.base (.popReg .rbx)) trivial (by decide) rfl
  have hd31 : decodeLinkedAt image 31 = some (.base .ret, 32) :=
    wrapper_decode_from_prefix htake 31 (.base .ret) trivial (by decide) rfl
  have hStepNonCall : ∀ {os tot nc cs s0 s2 inst nextPc},
      ExecRALinkedInclusive image [ic] readable writable havoc os tot nc cs s0 s2 →
      s0.halted = false → decodeLinkedAt image s0.pc = some (inst, nextPc) →
      (∀ rel, inst ≠ .callRel32 rel) → s2.halted = true →
      ∃ s1 os' tot' nc', stepRANonCall readable writable inst s0 nextPc = some s1 ∧
        os = os' + 1 ∧ tot = 1 + tot' ∧ nc = 1 + nc' ∧
        ExecRALinkedInclusive image [ic] readable writable havoc os' tot' nc' cs s1 s2 := by
    intro os tot nc cs s0 s2 inst nextPc hex hrun hdec hnc hf
    cases hex with
    | refl => rw [hrun] at hf; cases hf
    | step h1 hrest =>
      match h1 with
      | .nonCall _ s1' inst' nextPc' _ hdec' hst' =>
        rw [hdec] at hdec'; cases hdec'; exact ⟨s1', _, _, _, hst', rfl, rfl, rfl, hrest⟩
      | .callRel32 _ rel _ _ _ _ _ _ _ _ hdec' _ _ _ _ _ _ _ _ =>
        rw [hdec] at hdec'; cases hdec'; exact absurd rfl (hnc rel)
  have hPush : ∀ {os tot nc cs s0},
      ExecRALinkedInclusive image [ic] readable writable havoc os tot nc cs s0 post →
      s0.halted = false → s0.pc = 0 →
      ∃ s1 os' tot' nc', s1.halted = false ∧ s1.pc = 1 ∧
        s1.regs .rdi = s0.regs .rdi ∧ s1.regs .rsi = s0.regs .rsi ∧
        s1.regs .rdx = s0.regs .rdx ∧ s1.regs .rcx = s0.regs .rcx ∧
        os = os' + 1 ∧ nc = 1 + nc' ∧
        ExecRALinkedInclusive image [ic] readable writable havoc os' tot' nc' cs s1 post := by
    intro os tot nc cs s0 hex hrun hpc
    have hd : decodeLinkedAt image s0.pc = some (.base (.pushReg .rbx), 1) := by rw [hpc]; exact hd0
    obtain ⟨s1, os', tot', nc', hst, hos, _, hnc, hrest⟩ :=
      hStepNonCall hex hrun hd (fun _ h => by cases h) hfin
    simp only [stepRANonCall] at hst; cases hst
    refine ⟨_, os', tot', nc', ?_, ?_, ?_, ?_, ?_, ?_, hos, hnc, hrest⟩ <;> first | exact hrun | rfl
  have hMov : ∀ {os tot nc cs s0 dst src p q},
      ExecRALinkedInclusive image [ic] readable writable havoc os tot nc cs s0 post →
      s0.halted = false → s0.pc = p → (dst == .rsp) = false →
      decodeLinkedAt image p = some (.base (.movRR dst src), q) →
      ∃ s1 os' tot' nc', s1.halted = false ∧ s1.pc = q ∧
        (∀ r, s1.regs r = if r == dst then s0.regs src else s0.regs r) ∧
        os = os' + 1 ∧ nc = 1 + nc' ∧
        ExecRALinkedInclusive image [ic] readable writable havoc os' tot' nc' cs s1 post := by
    intro os tot nc cs s0 dst src p q hex hrun hpc hdst hdp
    have hd : decodeLinkedAt image s0.pc = some (.base (.movRR dst src), q) := by rw [hpc]; exact hdp
    obtain ⟨s1, os', tot', nc', hst, hos, _, hnc, hrest⟩ :=
      hStepNonCall hex hrun hd (fun _ h => by cases h) hfin
    simp only [stepRANonCall, hdst, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
    refine ⟨_, os', tot', nc', ?_, ?_, ?_, hos, hnc, hrest⟩
    · exact hrun
    · rfl
    · intro _; rfl
  obtain ⟨s1, os1, _, nc1, hr1, hp1, h1rdi, h1rsi, h1rdx, h1rcx, hos0, hnc0, h1⟩ := hPush hinc rfl rfl
  obtain ⟨s2, os2, _, nc2, hr2, hp2, h2reg, hos1, hnc1, h2⟩ := hMov h1 hr1 hp1 rfl hd1
  obtain ⟨s3, os3, _, nc3, hr3, hp3, h3reg, hos2, hnc2, h3⟩ := hMov h2 hr2 hp2 rfl hd4
  obtain ⟨s4, os4, _, nc4, hr4, hp4, h4reg, hos3, hnc3, h4⟩ := hMov h3 hr3 hp3 rfl hd7
  obtain ⟨s5, os5, _, nc5, hr5, hp5, h5reg, hos4, hnc4, h5⟩ := hMov h4 hr4 hp4 rfl hd10
  obtain ⟨s6, os6, _, nc6, hr6, hp6, h6reg, hos5, hnc5, h6⟩ := hMov h5 hr5 hp5 rfl hd13
  obtain ⟨s7, os7, _, nc7, hr7, hp7, h7reg, hos6, hnc6, h7⟩ := hMov h6 hr6 hp6 rfl hd16
  have h7rdi : s7.regs .rdi = init.rdi := by
    simp only [h7reg, h6reg, h5reg, h4reg, h3reg, h2reg, beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact h1rdi
  have h7rsi : s7.regs .rsi = init.rsi := by
    simp only [h7reg, h6reg, h5reg, h4reg, h3reg, h2reg, beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact h1rsi
  have h7rdx : s7.regs .rdx = init.rdx := by
    simp only [h7reg, h6reg, h5reg, h4reg, h3reg, h2reg, beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact h1rdx
  have h7rcx : s7.regs .rcx = init.rcx := by
    simp only [h7reg, h6reg, h5reg, h4reg, h3reg, h2reg, beq_iff_eq, reduceCtorEq, ↓reduceIte]; exact h1rcx
  cases h7 with
  | refl => rw [hr7] at hfin; cases hfin
  | step hcall h8 =>
    cases hcall with
    | nonCall _ _ _ _ hdec' hst' => rw [hp7, hd19] at hdec'; cases hdec'; cases hst'
    | callRel32 _ _ targetOff ic' _ _ cInsns _ _ hdec' _ htgt hmemIc' _ _ _ _ _ =>
      rw [hp7, hd19] at hdec'; cases hdec'
      have hEqIc : ic' = ic := List.mem_singleton.mp hmemIc'
      have ht128 : targetOff = 128 := by
        have : applyRel32 24 (BitVec.ofNat 32 (128 - 24)) = some 128 := by decide
        rw [this] at htgt; exact (Option.some.inj htgt).symm
      have hTail : ∀ (s8 : RALinkedState) (os8 tot8 nc8 : Nat) (cs8 : List ExecutedCallSite),
          s8.halted = false → s8.pc = 24 →
          ExecRALinkedInclusive image [ic] readable writable havoc os8 tot8 nc8 cs8 s8 post →
          os8 = 4 ∧ nc8 = 4 ∧ cs8 = [] := by
        intro s8 os8 tot8 nc8 cs8 hrun8 hpc8 hex8
        obtain ⟨s9, os9, _, nc9, hr9, hp9, _, hos8, hnc8, h9⟩ := hMov hex8 hrun8 hpc8 rfl hd24
        obtain ⟨s10, os10, _, nc10, hr10, hp10, _, hos9, hnc9, h10⟩ := hMov h9 hr9 hp9 rfl hd27
        have hd30' : decodeLinkedAt image s10.pc = some (.base (.popReg .rbx), 31) := by rw [hp10]; exact hd30
        obtain ⟨s11, os11, _, nc11, hst11, hos10, _, hnc10, h11⟩ :=
          hStepNonCall h10 hr10 hd30' (fun _ h => by cases h) hfin
        simp only [stepRANonCall] at hst11
        split at hst11
        · cases hst11
          obtain ⟨s12, os12, _, nc12, hst12, hos11, _, hnc11, h12⟩ :=
            hStepNonCall h11 hr10 hd31 (fun _ h => by cases h) hfin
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

private theorem lookupCtInv_shift0_mem :
    ∀ (xs : NobleWholeProtocolCryptoByteProof.CtInv) (p : Nat) (u : NobleWholeProtocolCryptoByteProof.CtTaint),
      NobleWholeProtocolCryptoByteProof.lookupCtInv
        (NobleWholeProtocolCryptoByteProof.shiftInv 0 xs) p = some u → (p, u) ∈ xs
  | [], _, _, h => by cases h
  | (q, v) :: tl, p, u, h => by
    have hshift : NobleWholeProtocolCryptoByteProof.shiftInv 0 ((q, v) :: tl) =
        (q, v) :: NobleWholeProtocolCryptoByteProof.shiftInv 0 tl := by
      simp [NobleWholeProtocolCryptoByteProof.shiftInv]
    rw [hshift] at h
    unfold NobleWholeProtocolCryptoByteProof.lookupCtInv at h
    split at h
    · rename_i he
      cases h
      simp only [beq_iff_eq] at he
      subst he
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (lookupCtInv_shift0_mem tl p u h)

/-- **Generic Real Machine-Code 3-Arg Wrapper `DagCallerModule` Factory (`mkVerifiedWrapperDagCaller`):**
Constructs a genuine, fully verified x86-64 `DagCallerModule` (with real 32-byte x86-64 caller
prefix, `validateRALinked = true`, `ExecRALinkedInclusive`, `LinkedPost`, `ComposedLeakageEnv`,
`composed_leakage_sound`, `InclusiveCalleeInterface`, and lifted instruction-derived
`CalleeLeakageContractHolds`) ONCE against an abstract child `CalleeSlotSpec`! -/
noncomputable def mkVerifiedWrapperDagCaller
    (nodeName fnHash : String)
    (callerTargetOff : Nat)
    (prog : X86_64StoreWorldSem.StoreWorldProg)
    (childSlot : CalleeSlotSpec)
    (ctInv : NobleWholeProtocolCryptoByteProof.CtInv)
    (entryTaint : NobleWholeProtocolCryptoByteProof.CtTaint)
    (hSlotOff : childSlot.targetOff = 128)
    (hConArity : childSlot.contract.arity = 3)
    (hStackEq : childSlot.contract.calleeStackBytes = childSlot.maxStack)
    (hCodeBudget : 128 + childSlot.maxCodeBytes < 2 ^ 30)
    (hLeakArity : childSlot.leakageReq.arity = 3)
    (hLeakName : childSlot.leakageReq.observerModelName = fullCtObserverName)
    (hLeakExtra : childSlot.leakageReq.extraPubMemEq = fun s1 s2 => s1.readable = s2.readable)
    (hProgBody : prog = X86_64StoreWorldSem.StoreWorldProg.mk 5 40
        (.call 4 0 childSlot.contract.fnHash [0, 1, 2]) 4 true ∨
      prog = X86_64StoreWorldSem.StoreWorldProg.mk 5 40
        (.callSW 4 0 childSlot.contract.fnHash [0, 1, 2]) 4 true)
    (hCfgOk : NobleWholeProtocolCryptoByteProof.checkCtCfg
      NobleE2ESpecToBytes.outerCksumInsts ctInv entryTaint [] true = true)
    (hInvSpills0 : ∀ p t, (p, t) ∈ ctInv → t.spills = 0)
    (hInvCall19 : ∀ t, (19, t) ∈ ctInv →
      NobleLeakageContract.callSiteCompatible
        (NobleLeakageContract.callerArgSecrecyFromTaint fullCtObserverName t DeclassificationPolicy.none)
        childSlot.leakageReq = true)
    (hInvPcs : ∀ p t, (p, t) ∈ ctInv →
      p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 7 ∨ p = 10 ∨ p = 13 ∨ p = 16 ∨ p = 19 ∨ p = 24 ∨ p = 27 ∨ p = 30 ∨ p = 31)
    (hEntryTaintPub : ∀ (init1 init2 : MemAbiInitState) (lim : Nat) (stk1 stk2 : Mem),
      childSlot.leakageReq.pubEq init1 init2 →
      NobleWholeProtocolCryptoByteProof.CtTaintAgree entryTaint
        (mkInitialRAState init1 lim stk1) (mkInitialRAState init2 lim stk2)) :
    DagCallerModule :=
  let plan := X86_64InclusiveAccounting.midCksumPlan
  let link0 : List X86_64CallLinkSem.LinkEntry := [⟨128, childSlot.contract⟩]
  let stackLim : Nat := 16 + childSlot.maxStack
  let selfCon : CalleeContract :=
    { fnHash           := fnHash
      arity            := 3
      precond          := childSlot.contract.precond
      specRet          := childSlot.contract.specRet
      specMem          := childSlot.contract.specMem
      calleeStackBytes := stackLim
      calleeFuel       := fun n => 64 + childSlot.contract.calleeFuel n
      arity_ok         := by
        intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 h2 _
        exact childSlot.contract.arity_ok a0 a1 a2 a3 b0 b1 b2 b3 mem r w
          (fun h => h0 (by omega)) (fun h => h1 (by omega))
          (fun h => h2 (by omega)) (fun h => by omega)
      entryPre         := childSlot.contract.entryPre
      entryPre_sound   := childSlot.contract.entryPre_sound
      readOnly         := childSlot.contract.readOnly
      readOnly_sound   := childSlot.contract.readOnly_sound
      calleeStepBound  := fun a0 a1 a2 a3 mem =>
        12 + childSlot.contract.calleeStepBound a0 a1 a2 a3 mem
      calleeStepBound_arity_ok := by
        intro a0 a1 a2 a3 b0 b1 b2 b3 mem h0 h1 h2 _
        have hb := childSlot.contract.calleeStepBound_arity_ok a0 a1 a2 a3 b0 b1 b2 b3 mem
          (fun h => h0 (by omega)) (fun h => h1 (by omega))
          (fun h => h2 (by omega)) (fun h => by omega)
        omega }
  have hLinkEq : ∀ (ic : InclusiveCallee),
      ic.callee.targetOff = childSlot.targetOff → ic.callee.contract = childSlot.contract →
      ic.callee.toLinkEntry = ⟨128, childSlot.contract⟩ := by
    intro ic hoff hcon; unfold RALinkedCallee.toLinkEntry; rw [hoff, hSlotOff, hcon]
  have hStaticEq : X86_64RegAllocLinkedSem.raStaticStackBound plan prog link0 = stackLim := by
    rcases hProgBody with rfl | rfl <;>
      simp [X86_64RegAllocLinkedSem.raStaticStackBound, X86_64RegAllocLinkedSem.raPlanCallerStack,
        X86_64RegAllocLinkedSem.raMaxCalleeCallStack, plan, X86_64InclusiveAccounting.midCksumPlan,
        link0, stackLim, hStackEq] <;> omega
  have hLinkWf0 : X86_64CallLinkSem.linkTableWellFormed link0 = true := by
    simp only [X86_64CallLinkSem.linkTableWellFormed, X86_64CallLinkSem.linkTargetsDistinctAux,
      link0, hConArity]
    rfl
  have hSafeStmtDirect : ∀ (init : MemAbiInitState) (writable : List MemRange),
      childSlot.contract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
      X86_64StoreWorldSem.SWStmtSafe link0 init.readable writable prog.body
        (X86_64CallLinkSem.initSlotEnv init.rdi init.rsi init.rdx init.rcx) { mem := init.mem0 } := by
    intro init writable hpre
    have har := (childSlot.contract.arity_ok init.rdi init.rsi init.rdx init.rcx
      init.rdi init.rsi init.rdx 0#64 init.mem0 init.readable writable
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => by omega)).1
    rcases hProgBody with rfl | rfl <;>
      exact ⟨⟨128, childSlot.contract⟩, rfl, har.mp hpre⟩
  have hEvalProgEq : ∀ (a0 a1 a2 a3 : BitVec 64) (mem : Mem),
      (X86_64StoreWorldSem.evalStoreWorldProg prog link0 a0 a1 a2 a3 mem).1 =
        childSlot.contract.specRet a0 a1 a2 a3 mem ∧
      (X86_64StoreWorldSem.evalStoreWorldProg prog link0 a0 a1 a2 a3 mem).2 =
        childSlot.contract.specMem a0 a1 a2 a3 mem := by
    intro a0 a1 a2 a3 mem
    have har := childSlot.contract.arity_ok a0 a1 a2 0#64 a0 a1 a2 a3 mem [] []
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun h => by omega)
    rcases hProgBody with rfl | rfl <;>
      exact ⟨har.2.1, har.2.2⟩
  let proBytes := X86_64RegAllocLinkedSem.emitRAPrologueBytes plan
  let argBytes := X86_64RegAllocLinkedSem.encodeLinkedInsts
    [.base (.movRR .rdi .r8), .base (.movRR .rsi .r9), .base (.movRR .rdx .r10)]
  let callBytes := X86_64RegAllocLinkedSem.encodeLinkedInst (.callRel32 (BitVec.ofInt 32 (128 - 24)))
  let stBytes := X86_64RegAllocLinkedSem.encodeLinkedInsts [.base (.movRR .r11 .rax)]
  let epiBytes := X86_64RegAllocLinkedSem.encodeLinkedInsts
    [.base (.movRR .rax .r11), .base (.popReg .rbx), .base .ret]
  have hPrefixConcat :
      proBytes ++ (argBytes ++ (callBytes ++ (stBytes ++ epiBytes))) = wrapperCallerPrefix32 := by
    decide
  have hChunks : ∀ (ic : InclusiveCallee),
      ic.callee.targetOff = childSlot.targetOff → ic.callee.contract = childSlot.contract →
      X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee] =
        [proBytes, argBytes, callBytes, stBytes, epiBytes,
         List.replicate (128 - 32) (0xCC : UInt8), ic.callee.calleeBytes] := by
    intro ic hoff hcon
    have hle := hLinkEq ic hoff hcon
    rcases hProgBody with rfl | rfl <;>
      (unfold X86_64RegAllocLinkedSem.emitRALinkedImageChunks;
       simp only [List.map_cons, List.map_nil, hle];
       dsimp only [X86_64RegAllocLinkedSem.emitRALinkedImageChunks.appendCallees,
         X86_64RegAllocLinkedSem.emitRALinkedStmtChunksAcc,
         X86_64RegAllocLinkedSem.emitRAEpilogueBytes];
       simp only [hoff, hSlotOff]; rfl)
  have hFlattenEq : ∀ (ic : InclusiveCallee),
      ic.callee.targetOff = childSlot.targetOff → ic.callee.contract = childSlot.contract →
      (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee]).flatten =
        wrapperCallerPrefix32 ++ (List.replicate (128 - 32) (0xCC : UInt8) ++ ic.callee.calleeBytes) := by
    intro ic hoff hcon
    rw [hChunks ic hoff hcon]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, ← List.append_assoc]
    have h5 : proBytes ++ argBytes ++ callBytes ++ stBytes ++ epiBytes = wrapperCallerPrefix32 := by
      simpa only [List.append_assoc] using hPrefixConcat
    rw [h5, List.append_assoc]
  have hPrefixEq : ∀ (ic : InclusiveCallee),
      ic.callee.targetOff = childSlot.targetOff → ic.callee.contract = childSlot.contract →
      (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee]).flatten.take 32 =
        wrapperCallerPrefix32 := by
    intro ic hoff hcon
    rw [hFlattenEq ic hoff hcon]
    have h32 : wrapperCallerPrefix32.length = 32 := by decide
    exact List.take_left' h32
  have hLenFor : ∀ (ic : InclusiveCallee),
      ic.callee.targetOff = childSlot.targetOff → ic.callee.contract = childSlot.contract →
      (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee]).flatten.length =
        128 + ic.callee.calleeBytes.length := by
    intro ic hoff hcon
    rw [hFlattenEq ic hoff hcon]
    have h32 : wrapperCallerPrefix32.length = 32 := by decide
    simp only [List.length_append, List.length_replicate, h32]
    omega
  have hValFor : ∀ (ic : InclusiveCallee),
      ic.callee.targetOff = childSlot.targetOff → ic.callee.contract = childSlot.contract →
      ic.callee.calleeBytes.length ≤ childSlot.maxCodeBytes →
      X86_64RegAllocLinkedSem.validateRALinked prog plan [ic.callee]
        (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee]) = true := by
    intro ic hoff hcon hlen
    have hle := hLinkEq ic hoff hcon
    have hHashBeq : (childSlot.contract.fnHash == childSlot.contract.fnHash) = true :=
      beq_self_eq_true _
    have hWfPlan : X86_64RegAllocLinkedSem.wfRALinkedPlan plan prog = true := by
      rcases hProgBody with rfl | rfl <;>
        (simp only [X86_64RegAllocLinkedSem.wfRALinkedPlan, plan,
          X86_64InclusiveAccounting.midCksumPlan]; rfl)
    have hProOk : ∀ (t : List (List UInt8)),
        X86_64RegAllocLinkedSem.consumeLinkedInsts
          (X86_64RegAllocLinkedSem.prologueSaveInsts plan) [] (proBytes :: t) 0 =
          .ok (proBytes.drop 1) t 1 := by
      intro t; rfl
    have hArgsOk : ∀ (t : List (List UInt8)),
        X86_64RegAllocLinkedSem.validatePrologueArgs plan 0
          X86_64RegAllocLinkedSem.raArgGprs (proBytes.drop 1) t 1 [] =
          .ok [] t 10 [2, 1, 0] := by
      intro t; rfl
    have hCallArgOk : ∀ (t : List (List UInt8)),
        X86_64RegAllocLinkedSem.validateCallArgLoads plan [2, 1, 0]
          X86_64RegAllocLinkedSem.raArgGprs [0, 1, 2] [] (argBytes :: t) 10 =
          .ok [] t 19 := by
      intro t; rfl
    have hCallRelOk : ∀ (t : List (List UInt8)),
        X86_64CallLinkSem.consumeBytesAt callBytes [] (callBytes :: t) 19 = .ok [] t 24 := by
      intro t; rfl
    have hCallStOk : ∀ (t : List (List UInt8)),
        X86_64RegAllocLinkedSem.consumeLinkedInsts [.base (.movRR .r11 .rax)] [] (stBytes :: t) 24 =
          .ok [] t 27 := by
      intro t; rfl
    have hEpiOk : ∀ (t : List (List UInt8)),
        X86_64RegAllocLinkedSem.consumeLinkedInsts
          (X86_64RegAllocLinkedSem.epilogueRestoreInsts plan (.reg .r11)) [] (epiBytes :: t) 27 =
          .ok [] t 32 := by
      intro t; rfl
    have hLoc4 : plan.loc? 4 = some (.reg .r11) := rfl
    have hStmtOk : ∀ (t : List (List UInt8)),
        X86_64RegAllocLinkedSem.validateRALinkedStmt plan link0 prog.body []
          (argBytes :: callBytes :: stBytes :: t) 10 [2, 1, 0] =
          .ok [] t 27 [4] := by
      intro t
      rcases hProgBody with rfl | rfl <;>
        (unfold X86_64RegAllocLinkedSem.validateRALinkedStmt;
         rw [show link0[0]? = some ⟨128, childSlot.contract⟩ from rfl, hLoc4];
         dsimp only;
         rw [hHashBeq, hConArity];
         simp only [List.length_cons, List.length_nil, show (3 == 3) = true from rfl,
           show decide (3 ≤ 4) = true from rfl, Bool.and_self, ↓reduceIte,
           X86_64RegAllocLinkedSem.storeRegToLocInsts];
         rw [hCallArgOk];
         rfl)
    rw [hChunks ic hoff hcon]
    unfold X86_64RegAllocLinkedSem.validateRALinked
    dsimp only
    rw [show [ic.callee].map RALinkedCallee.toLinkEntry = link0 by simp [hle, link0]]
    rw [hWfPlan, hLinkWf0]
    simp only [Bool.and_self, ↓reduceIte]
    rw [hProOk]; dsimp only
    rw [hArgsOk]; dsimp only
    rw [hStmtOk]; dsimp only
    have hRetOk : prog.retSlot = 4 := by rcases hProgBody with rfl | rfl <;> rfl
    rw [hRetOk]
    simp only [show ([4] : List Nat).contains 4 = true from rfl, ↓reduceIte]
    rw [hLoc4]; dsimp only
    rw [hEpiOk]; dsimp only
    unfold X86_64RegAllocLinkedSem.validatePlacedCallees
    simp only [hoff, hSlotOff, show 32 ≤ 128 by decide, ↓reduceIte]
    have hpad : X86_64CallLinkSem.consumePadBytesAt (128 - 32) []
        [List.replicate (128 - 32) (0xCC : UInt8), ic.callee.calleeBytes] 32 =
        .ok [] [ic.callee.calleeBytes] 128 := rfl
    rw [hpad]
    cases hcb : ic.callee.calleeBytes with
    | nil => rfl
    | cons b0 bs =>
      dsimp only
      have hlt : 128 + (b0 :: bs).length < 2 ^ 31 := by rw [← hcb]; omega
      rw [consumeBytesFastPc_self_chunk b0 bs 128 hlt]
      rfl
  let mkCtSite : InclusiveCallee → ObserverModel → List MemRange → List MemRange → CtSite :=
    fun ic obs readable writable =>
      { image      := (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee]).flatten
        base       := 0
        prog       := NobleE2ESpecToBytes.outerCksumInsts
        inv        := ctInv
        entry      := entryTaint
        verdictPcs := []
        allowCalls := true
        children   := [ic.callee]
        rr         := readable
        wr         := writable
        childTrace := obs.calleeTrace }
  { nodeName             := nodeName
    callerProg           := prog
    callerPlan           := plan
    callerTargetOff      := callerTargetOff
    callerPrefixBytes    := wrapperCallerPrefix32
    callerPrefixNonEmpty := by decide
    selfContract         := selfCon
    selfLeakage          := childSlot.leakageReq
    selfLeakageArity     := by omega
    localOverhead        := wrapperNonCallInsns
    localFrame           := 8
    localCodeOverhead    := 128
    childSlots           := [childSlot]
    childSlotsNonEmpty   := by intro h; cases h
    codeBudgetLt         := by simp only [List.foldr_cons, List.foldr_nil, Nat.add_zero]; exact hCodeBudget
    entryPre             := fun init writable =>
      childSlot.contract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable
    imageChunksFor       := fun ics =>
      match ics with
      | [ic] => X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee]
      | _    => []
    ctSiteFor            := fun ics obss readable writable =>
      match ics, obss with
      | [ic], [obs] => mkCtSite ic obs readable writable
      | _, _        => mkCtSite (rfc1071InclusiveCallee 128) rfc1071InstrDerivedObserver readable writable
    siteObsFor           := fun _ obss =>
      match obss with
      | [obs] => obs
      | _     => rfc1071InstrDerivedObserver
    liftCallee           := fun ics hIfaces =>
      match ics with
      | [ic] =>
        let hIface1 : ∀ lc ∈ [ic.callee], CalleeInterfaceHolds lc := fun lc hlc => by
          rcases List.mem_singleton.mp hlc with rfl
          exact (hIfaces ic (List.mem_singleton_self ic)).iface
        { callee :=
            { targetOff   := callerTargetOff
              contract    := selfCon
              calleeBytes := (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee]).flatten
              execFn      := X86_64RegAllocLinkedSem.execRALinkedCalleeFn [ic.callee] hIface1 stackLim
              peakStackFn := X86_64RegAllocLinkedSem.peakStackRALinkedCalleeFn [ic.callee] hIface1 stackLim }
          inclusiveInsnsFn := X86_64InclusiveAccounting.execRALinkedInclusiveInsnsFn [ic] hIfaces stackLim
          inclusiveBoundFn := fun a0 a1 a2 a3 m =>
            wrapperNonCallInsns + 1 + ic.inclusiveBoundFn a0 a1 a2 a3 m }
      | _ => rfc1071InclusiveCallee callerTargetOff
    liftObserver         := fun ics obss =>
      match ics, obss with
      | [ic], [obs] => mkWrapperLiftedObserver ic obs stackLim
      | _, _        => rfc1071InstrDerivedObserver
    caller_code_bound := by
      intro ics obss hSat
      rcases hSat with ⟨hlen1, hlen2, hEach⟩
      cases ics with
      | nil => simp at hlen1
      | cons ic rest =>
        cases rest with
        | cons _ _ => simp at hlen1
        | nil =>
          cases obss with
          | nil => simp at hlen2
          | cons obs obsr =>
            cases obsr with
            | cons _ _ => simp at hlen2
            | nil =>
              have h0 := hEach 0 (by simp) (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              have hVal := hValFor ic h0.1 h0.2.1 h0.2.2.2.1
              have hPre32 := hPrefixEq ic h0.1 h0.2.1
              have hLenEq := hLenFor ic h0.1 h0.2.1
              have hPLen : wrapperCallerPrefix32.length = 32 := by decide
              refine ⟨hVal, by rw [hPLen]; exact hPre32, ?_⟩
              simp only [List.foldr_cons, List.foldr_nil, Nat.add_zero]
              omega
    caller_inclusive_sound := by
      intro ics obss hSat init writable lim stk0 havoc hAlign hStk hDisj hPre
      rcases hSat with ⟨hlen1, hlen2, hEach⟩
      cases ics with
      | nil => simp at hlen1
      | cons ic rest =>
        cases rest with
        | cons _ _ => simp at hlen1
        | nil =>
          cases obss with
          | nil => simp at hlen2
          | cons obs obsr =>
            cases obsr with
            | cons _ _ => simp at hlen2
            | nil =>
              have h0 := hEach 0 (by simp) (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              have hOff := h0.1
              have hCon := h0.2.1
              have hLen := h0.2.2.2.1
              have hMemIndep := h0.2.2.2.2.2.1
              have hIface := h0.2.2.2.2.2.2.2.1
              have hle := hLinkEq ic hOff hCon
              have hLinkWf : X86_64CallLinkSem.linkTableWellFormed [ic.callee.toLinkEntry] = true := by
                rw [hle]; exact hLinkWf0
              have hSafeStmt : X86_64StoreWorldSem.SWStmtSafe [ic.callee.toLinkEntry]
                  init.readable writable prog.body
                  (X86_64CallLinkSem.initSlotEnv init.rdi init.rsi init.rdx init.rcx)
                  { mem := init.mem0 } := by
                rw [hle]; exact hSafeStmtDirect init writable hPre
              have hVal := hValFor ic hOff hCon hLen
              have hStkBound : X86_64RegAllocLinkedSem.raStaticStackBound plan prog
                  [ic.callee.toLinkEntry] ≤ lim := by
                rw [hle, hStaticEq]
                simp only [List.foldr_cons, List.foldr_nil, Nat.max_eq_left (Nat.zero_le _),
                  hCon, hStackEq] at hStk
                dsimp only [stackLim]; omega
              obtain ⟨steps, post, hexRA, _, hpost⟩ :=
                X86_64RegAllocLinkedSem.validateRALinked_sound prog plan [ic.callee]
                  (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee])
                  hVal init writable lim stk0 havoc
                  ⟨hAlign, hStkBound, hDisj, hSafeStmt, fun lc hlc => by
                    rcases List.mem_singleton.mp hlc with rfl; exact hIface.iface⟩
              have hAllIface : ∀ x ∈ ([ic] : List InclusiveCallee), InclusiveCalleeInterface x := by
                intro x hx; rcases List.mem_singleton.mp hx with rfl; exact hIface
              obtain ⟨totalInsns, nonCallInsns, callSites, hinc, _, _, hleBnd, _, _⟩ :=
                (X86_64InclusiveAccounting.execRALinkedInclusive_corresponds_to_concrete_exec
                  (callees := [ic]) hLinkWf hAllIface).1 hexRA
              obtain ⟨_, hnc11, cInsns, hcsEq⟩ :=
                generic_wrapper_structure ic (hPrefixEq ic hOff hCon) hMemIndep hinc hpost.1
              rw [hnc11, hcsEq] at hleBnd
              simp only [sumCallSiteBounds, List.foldr_cons, List.foldr_nil, Nat.add_zero,
                X86_64InclusiveAccounting.callInstructionCost] at hleBnd ⊢
              exact ⟨steps, totalInsns, nonCallInsns, callSites, post, hinc, hnc11, by omega, hpost⟩
    caller_ct_sound := by
      intro ics obss hSat readable writable init1 init2 stk1 stk2 hv1 hv2 lim
        hr1 hr2 hPub hAlign hStk hD1 hD2 hP1 hP2
      rcases hSat with ⟨hlen1, hlen2, hEach⟩
      cases ics with
      | nil => simp at hlen1
      | cons ic rest =>
        cases rest with
        | cons _ _ => simp at hlen1
        | nil =>
          cases obss with
          | nil => simp at hlen2
          | cons obs obsr =>
            cases obsr with
            | cons _ _ => simp at hlen2
            | nil =>
              have h0 := hEach 0 (by simp) (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              have hOff := h0.1
              have hCon := h0.2.1
              have hLen := h0.2.2.2.1
              have hIface := h0.2.2.2.2.2.2.2.1
              have hPc := h0.2.2.2.2.2.2.2.2.1
              have hBr := h0.2.2.2.2.2.2.2.2.2.1
              have hMem := h0.2.2.2.2.2.2.2.2.2.2.1
              have hCall := h0.2.2.2.2.2.2.2.2.2.2.2.1
              have hLeak := h0.2.2.2.2.2.2.2.2.2.2.2.2
              subst hr1
              have htake := hPrefixEq ic hOff hCon
              have hle := hLinkEq ic hOff hCon
              have hSafe1 : X86_64StoreWorldSem.SWStmtSafe [ic.callee.toLinkEntry]
                  init1.readable writable prog.body
                  (X86_64CallLinkSem.initSlotEnv init1.rdi init1.rsi init1.rdx init1.rcx)
                  { mem := init1.mem0 } := by
                rw [hle]; exact hSafeStmtDirect init1 writable hP1
              have hSafe2 : X86_64StoreWorldSem.SWStmtSafe [ic.callee.toLinkEntry]
                  init2.readable writable prog.body
                  (X86_64CallLinkSem.initSlotEnv init2.rdi init2.rsi init2.rdx init2.rcx)
                  { mem := init2.mem0 } := by
                rw [hle]; exact hSafeStmtDirect init2 writable hP2
              have hVal := hValFor ic hOff hCon hLen
              have hStkBound : X86_64RegAllocLinkedSem.raStaticStackBound plan prog
                  [ic.callee.toLinkEntry] ≤ lim := by
                rw [hle, hStaticEq]
                simp only [List.foldr_cons, List.foldr_nil, Nat.max_eq_left (Nat.zero_le _),
                  hCon, hStackEq] at hStk
                dsimp only [stackLim]; omega
              have hAl2 : init2.rsp0.toNat % 16 = 8 := by rw [← hPub.1]; exact hAlign
              obtain ⟨n1, post1, hex1, _, hpost1⟩ :=
                X86_64RegAllocLinkedSem.validateRALinked_sound prog plan [ic.callee]
                  (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee])
                  hVal init1 writable lim stk1 hv1
                  ⟨hAlign, hStkBound, hD1, hSafe1, fun lc hlc => by
                    rcases List.mem_singleton.mp hlc with rfl; exact hIface.iface⟩
              obtain ⟨n2, post2, hex2, _, hpost2⟩ :=
                X86_64RegAllocLinkedSem.validateRALinked_sound prog plan [ic.callee]
                  (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee])
                  hVal init2 writable lim stk2 hv2
                  ⟨hAl2, hStkBound, hr2.symm ▸ hD2, hSafe2, fun lc hlc => by
                    rcases List.mem_singleton.mp hlc with rfl; exact hIface.iface⟩
              have hex2' : ExecRALinked
                  (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee]).flatten
                  [ic.callee] init1.readable writable hv2 n2 (mkInitialRAState init2 lim stk2) post2 :=
                hr2 ▸ hex2
              obtain ⟨tr1, hlog1⟩ := NobleE2ESpecToBytes.execRALinked_to_ctLogged obs.calleeTrace hex1
              obtain ⟨tr2, hlog2⟩ := NobleE2ESpecToBytes.execRALinked_to_ctLogged obs.calleeTrace hex2'
              have hd0  := wrapper_decode_from_prefix htake 0  (.base (.pushReg .rbx)) trivial (by decide) rfl
              have hd1  := wrapper_decode_from_prefix htake 1  (.base (.movRR .r8 .rdi)) trivial (by decide) rfl
              have hd4  := wrapper_decode_from_prefix htake 4  (.base (.movRR .r9 .rsi)) trivial (by decide) rfl
              have hd7  := wrapper_decode_from_prefix htake 7  (.base (.movRR .r10 .rdx)) trivial (by decide) rfl
              have hd10 := wrapper_decode_from_prefix htake 10 (.base (.movRR .rdi .r8)) trivial (by decide) rfl
              have hd13 := wrapper_decode_from_prefix htake 13 (.base (.movRR .rsi .r9)) trivial (by decide) rfl
              have hd16 := wrapper_decode_from_prefix htake 16 (.base (.movRR .rdx .r10)) trivial (by decide) rfl
              have hd19 := wrapper_decode_from_prefix htake 19 (.callRel32 (BitVec.ofNat 32 (128 - 24))) trivial (by decide) rfl
              have hd24 := wrapper_decode_from_prefix htake 24 (.base (.movRR .r11 .rax)) trivial (by decide) rfl
              have hd27 := wrapper_decode_from_prefix htake 27 (.base (.movRR .rax .r11)) trivial (by decide) rfl
              have hd30 := wrapper_decode_from_prefix htake 30 (.base (.popReg .rbx)) trivial (by decide) rfl
              have hd31 := wrapper_decode_from_prefix htake 31 (.base .ret) trivial (by decide) rfl
              have hSiteChecked : (mkCtSite ic obs init1.readable writable).Checked :=
                ⟨hCfgOk, hd0, hd1, hd4, hd7, hd10, hd13, hd16, hd19, hd24, hd27, hd30, hd31, trivial⟩
              have hEnv : ComposedLeakageEnv (mkCtSite ic obs init1.readable writable) obs :=
                { obs_full_pc   := hPc
                  obs_full_br   := hBr
                  obs_full_mem  := hMem
                  obs_full_call := hCall
                  obs_matches   := rfl
                  unique_callees := by
                    intro l r hl hr _
                    simp only [mkCtSite, List.mem_singleton] at hl hr
                    rw [hl, hr]
                  abi_sound := by
                    intro l hl
                    simp only [mkCtSite, List.mem_singleton] at hl
                    subst hl; exact hIface.iface
                  calleeContract := fun _ => childSlot.leakageReq
                  callerDeclass  := DeclassificationPolicy.none
                  callee_sound := by
                    intro l hl
                    simp only [mkCtSite, List.mem_singleton] at hl
                    subst hl; exact hLeak
                  call_sites_compatible := by
                    intro pc rel next t lc _ hdec _ hat
                    dsimp only [CtSite.atPc, mkCtSite] at hat hdec
                    have hmem := lookupCtInv_shift0_mem ctInv pc t hat
                    have hpc19 : pc = 19 := by
                      rcases hInvPcs pc t hmem with
                        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                      · rw [hd0] at hdec; cases hdec
                      · rw [hd1] at hdec; cases hdec
                      · rw [hd4] at hdec; cases hdec
                      · rw [hd7] at hdec; cases hdec
                      · rw [hd10] at hdec; cases hdec
                      · rw [hd13] at hdec; cases hdec
                      · rw [hd16] at hdec; cases hdec
                      · rfl
                      · rw [hd24] at hdec; cases hdec
                      · rw [hd27] at hdec; cases hdec
                      · rw [hd30] at hdec; cases hdec
                      · rw [hd31] at hdec; cases hdec
                    subst hpc19
                    rw [hLeak.1, hLeakName]
                    exact hInvCall19 t hmem
                  call_sites_declass_agree := by
                    intro _ _ _ _ _ _ _ _ _ _ _ _
                    exact ⟨fun _ _ h => by simp [DeclassificationPolicy.none, DeclassificationPolicy.isArgDeclassified] at h,
                      by rw [hLeakExtra]; rfl⟩ }
              have hSafeCt : ∀ b hv s, (mkCtSite ic obs init1.readable writable).Safe b hv s := by
                intro b hv s _ x _ _ _ t hat
                have hmem := lookupCtInv_shift0_mem ctInv x.pc t hat
                have hsp0 := hInvSpills0 x.pc t hmem
                have hspFalse : ∀ i, i < 16 → t.spillPub i = false := by
                  intro i hi; simp [NobleWholeProtocolCryptoByteProof.CtTaint.spillPub, hi, hsp0]
                refine ⟨(fun i hi hpub => by rw [hspFalse i hi] at hpub; cases hpub),
                  (fun _ _ _ _ hperm => by simp [CtSite.permit, mkCtSite] at hperm),
                  (fun _ _ _ _ _ _ i hi hpub => by rw [hspFalse i hi] at hpub; cases hpub)⟩
              have hAgree := hEntryTaintPub init1 init2 lim stk1 stk2 hPub
              have ⟨hnm, htr, hobs⟩ := composed_leakage_sound (bit := false) hSiteChecked hEnv
                (hSafeCt false hv1 _) (hSafeCt false hv2 _) rfl rfl rfl rfl hAgree
                hlog1 hlog2 hpost1.1 hpost2.1
              exact ⟨hSiteChecked, ⟨hEnv⟩, n1, n2, post1, post2, tr1, tr2,
                hlog1, hlog2, hpost1.1, hpost2.1, hnm, htr, hobs⟩
    caller_derives_interface := by
      intro ics obss hSat hIfaces
      rcases hSat with ⟨hlen1, hlen2, hEach⟩
      cases ics with
      | nil => simp at hlen1
      | cons ic rest =>
        cases rest with
        | cons _ _ => simp at hlen1
        | nil =>
          cases obss with
          | nil => simp at hlen2
          | cons obs obsr =>
            cases obsr with
            | cons _ _ => simp at hlen2
            | nil =>
              have h0 := hEach 0 (by simp) (by simp) (by simp)
              simp only [List.getElem_cons_zero] at h0
              have hOff := h0.1
              have hCon := h0.2.1
              have hLen := h0.2.2.2.1
              have hMemIndep := h0.2.2.2.2.2.1
              have hIface := h0.2.2.2.2.2.2.2.1
              have hPc := h0.2.2.2.2.2.2.2.2.1
              have hBr := h0.2.2.2.2.2.2.2.2.2.1
              have hMem := h0.2.2.2.2.2.2.2.2.2.2.1
              have hLeak := h0.2.2.2.2.2.2.2.2.2.2.2.2
              have hle := hLinkEq ic hOff hCon
              have hLinkWf : X86_64CallLinkSem.linkTableWellFormed [ic.callee.toLinkEntry] = true := by
                rw [hle]; exact hLinkWf0
              have hVal := hValFor ic hOff hCon hLen
              have htake := hPrefixEq ic hOff hCon
              let hIface1 : ∀ lc ∈ [ic.callee], CalleeInterfaceHolds lc := fun lc hlc => by
                rcases List.mem_singleton.mp hlc with rfl; exact hIface.iface
              let selfLc : RALinkedCallee :=
                { targetOff   := callerTargetOff
                  contract    := selfCon
                  calleeBytes := (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee]).flatten
                  execFn      := X86_64RegAllocLinkedSem.execRALinkedCalleeFn [ic.callee] hIface1 stackLim
                  peakStackFn := X86_64RegAllocLinkedSem.peakStackRALinkedCalleeFn [ic.callee] hIface1 stackLim }
              have hSelfStkLe : selfLc.contract.calleeStackBytes ≤
                  8 + ([ic] : List InclusiveCallee).foldr
                    (fun c acc => Nat.max (8 + c.callee.contract.calleeStackBytes) acc) 0 := by
                simp only [selfLc, selfCon, List.foldr_cons, List.foldr_nil,
                  Nat.max_eq_left (Nat.zero_le _), hCon, hStackEq]
                dsimp only [stackLim]; omega
              have hStkEq : X86_64RegAllocLinkedSem.raStaticStackBound plan prog
                  [ic.callee.toLinkEntry] = stackLim := by rw [hle]; exact hStaticEq
              have hCalleeIface : CalleeInterfaceHolds selfLc := by
                refine ⟨?_, ?_, ?_⟩
                · intro init writable halign hdisj hpre
                  have hSafeStmt : X86_64StoreWorldSem.SWStmtSafe [ic.callee.toLinkEntry]
                      init.readable writable prog.body
                      (X86_64CallLinkSem.initSlotEnv init.rdi init.rsi init.rdx init.rcx)
                      { mem := init.mem0 } := by
                    rw [hle]; exact hSafeStmtDirect init writable hpre
                  obtain ⟨steps, postS, hexRA, _, hpost⟩ :=
                    X86_64RegAllocLinkedSem.validateRALinked_sound prog plan [ic.callee]
                      (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee])
                      hVal init writable stackLim init.mem0 X86_64RegAllocLinkedSem.raDefaultHavoc
                      ⟨halign, hStkEq ▸ Nat.le_refl _, hdisj, hSafeStmt, hIface1⟩
                  obtain ⟨_, _, _, hinc, _, _, _, _, _⟩ :=
                    (X86_64InclusiveAccounting.execRALinkedInclusive_corresponds_to_concrete_exec
                      (callees := [ic]) hLinkWf hIfaces).1 hexRA
                  obtain ⟨hSteps12, _, _, _⟩ :=
                    generic_wrapper_structure ic htake hMemIndep hinc hpost.1
                  have hrun := execRALinked_singleton_to_runDet_local hIface1 hexRA hpost.1
                  have hEval := hEvalProgEq init.rdi init.rsi init.rdx init.rcx init.mem0
                  have hRax : postS.regs .rax = selfCon.specRet init.rdi init.rsi init.rdx init.rcx init.mem0 := by
                    have hr := hpost.2.2.2.1
                    simp only [List.map_cons, List.map_nil, hle] at hr
                    exact hr.trans hEval.1
                  have hMemOut : ∀ addr, (X86_64RegAllocLinkedSem.raPostToMemPost init stackLim postS).mem addr =
                      selfCon.specMem init.rdi init.rsi init.rdx init.rcx init.mem0 addr := by
                    intro addr
                    have hm := hpost.2.2.2.2.2.1 addr
                    simp only [List.map_cons, List.map_nil, hle] at hm
                    exact hm.trans (congrFun hEval.2 addr)
                  have hPeakLe : postS.peakStack ≤ selfLc.contract.calleeStackBytes := by
                    have hp := hpost.2.2.2.2.2.2.2.2.2.2.2.2.2
                    simp only [List.map_cons, List.map_nil, hle] at hp
                    exact Nat.le_trans hp (Nat.le_of_eq hStaticEq)
                  refine ⟨steps, postS.peakStack, X86_64RegAllocLinkedSem.raPostToMemPost init stackLim postS,
                    by show steps ≤ 12 + _; omega,
                    hPeakLe,
                    ?_, ?_,
                    hRax, hMemOut,
                    hpost.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.1,
                    hpost.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.1,
                    hpost.2.2.2.2.2.2.2.2.2.2.2.1, hpost.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    hpost.2.2.1, hpost.2.1, ?_, ?_⟩
                  · simp only [selfLc, X86_64RegAllocLinkedSem.execRALinkedCalleeFn]
                    exact congrArg (Option.map (X86_64RegAllocLinkedSem.raPostToMemPost init stackLim)) hrun
                  · simp only [selfLc, X86_64RegAllocLinkedSem.peakStackRALinkedCalleeFn]
                    exact congrArg (Option.map RALinkedState.peakStack) hrun
                  · intro f1 f2 p1 p2 h1 h2
                    simp only [selfLc, X86_64RegAllocLinkedSem.execRALinkedCalleeFn] at h1 h2
                    cases hr1 : X86_64RegAllocLinkedSem.runRALinkedDet _ [ic.callee] hIface1
                        init.readable writable X86_64RegAllocLinkedSem.raDefaultHavoc f1 _ with
                    | none => rw [hr1] at h1; cases h1
                    | some s1 =>
                      rw [hr1] at h1; injection h1 with hp1; subst hp1
                      cases hr2 : X86_64RegAllocLinkedSem.runRALinkedDet _ [ic.callee] hIface1
                          init.readable writable X86_64RegAllocLinkedSem.raDefaultHavoc f2 _ with
                      | none => rw [hr2] at h2; cases h2
                      | some s2 =>
                        rw [hr2] at h2; injection h2 with hp2; subst hp2
                        rw [runRALinkedDet_fuel_det_local f1 f2 _ s1 s2 hr1 hr2]
                  · intro f1 f2 pk1 pk2 h1 h2
                    simp only [selfLc, X86_64RegAllocLinkedSem.peakStackRALinkedCalleeFn] at h1 h2
                    cases hr1 : X86_64RegAllocLinkedSem.runRALinkedDet _ [ic.callee] hIface1
                        init.readable writable X86_64RegAllocLinkedSem.raDefaultHavoc f1 _ with
                    | none => rw [hr1] at h1; cases h1
                    | some s1 =>
                      rw [hr1] at h1; injection h1 with hp1; subst hp1
                      cases hr2 : X86_64RegAllocLinkedSem.runRALinkedDet _ [ic.callee] hIface1
                          init.readable writable X86_64RegAllocLinkedSem.raDefaultHavoc f2 _ with
                      | none => rw [hr2] at h2; cases h2
                      | some s2 =>
                        rw [hr2] at h2; injection h2 with hp2; subst hp2
                        rw [runRALinkedDet_fuel_det_local f1 f2 _ s1 s2 hr1 hr2]
                · have hfr := hIface.iface.2.1
                  rw [hCon] at hfr
                  exact hfr
                · have hloc := hIface.iface.2.2
                  rw [hCon] at hloc
                  exact hloc
              have hSelfIncIface : InclusiveCalleeInterface
                  { callee := selfLc
                    inclusiveInsnsFn := X86_64InclusiveAccounting.execRALinkedInclusiveInsnsFn [ic] hIfaces stackLim
                    inclusiveBoundFn := fun a0 a1 a2 a3 m =>
                      wrapperNonCallInsns + 1 + ic.inclusiveBoundFn a0 a1 a2 a3 m } := by
                have hdet : ∀ init writable f1 f2 n1 n2,
                    X86_64InclusiveAccounting.execRALinkedInclusiveInsnsFn [ic] hIfaces stackLim
                      selfLc.calleeBytes writable f1 init = some n1 →
                    X86_64InclusiveAccounting.execRALinkedInclusiveInsnsFn [ic] hIfaces stackLim
                      selfLc.calleeBytes writable f2 init = some n2 →
                    n1 = n2 := by
                  intro init writable f1 f2 n1 n2 h1 h2
                  simp only [X86_64InclusiveAccounting.execRALinkedInclusiveInsnsFn] at h1 h2
                  cases hr1 : X86_64InclusiveAccounting.runRALinkedInclusiveDet _ _ _ _ _ _ f1 _ 0 with
                  | none => rw [hr1] at h1; cases h1
                  | some p1 =>
                    cases hr2 : X86_64InclusiveAccounting.runRALinkedInclusiveDet _ _ _ _ _ _ f2 _ 0 with
                    | none => rw [hr2] at h2; cases h2
                    | some p2 =>
                      rw [hr1] at h1; rw [hr2] at h2
                      have hp := runRALinkedInclusiveDet_fuel_det_local f1 f2 _ 0 p1 p2 hr1 hr2
                      subst hp; exact (Option.some.inj h1).symm.trans (Option.some.inj h2)
                refine ⟨hCalleeIface, ?_, hdet⟩
                intro init writable fuel post halign hdisj hpre hex
                have hSafeStmt : X86_64StoreWorldSem.SWStmtSafe [ic.callee.toLinkEntry]
                    init.readable writable prog.body
                    (X86_64CallLinkSem.initSlotEnv init.rdi init.rsi init.rdx init.rcx)
                    { mem := init.mem0 } := by
                  rw [hle]; exact hSafeStmtDirect init writable hpre
                obtain ⟨steps, postS, hexRA, _, hpost⟩ :=
                  X86_64RegAllocLinkedSem.validateRALinked_sound prog plan [ic.callee]
                    (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee])
                    hVal init writable stackLim init.mem0 X86_64RegAllocLinkedSem.raDefaultHavoc
                    ⟨halign, hStkEq ▸ Nat.le_refl _, hdisj, hSafeStmt, hIface1⟩
                obtain ⟨totalInsns, nonCallInsns, callSites, hinc, _, hTotEq, hleBnd, _, _⟩ :=
                  (X86_64InclusiveAccounting.execRALinkedInclusive_corresponds_to_concrete_exec
                    (callees := [ic]) hLinkWf hIfaces).1 hexRA
                obtain ⟨_, hnc11, cInsns, hcsEq⟩ :=
                  generic_wrapper_structure ic htake hMemIndep hinc hpost.1
                rw [hnc11, hcsEq] at hleBnd
                rw [hnc11] at hTotEq
                simp only [sumCallSiteBounds, List.foldr_cons, List.foldr_nil, Nat.add_zero,
                  X86_64InclusiveAccounting.callInstructionCost] at hleBnd
                have hrunInc : X86_64InclusiveAccounting.runRALinkedInclusiveDet
                    (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee]).flatten
                    [ic] hIfaces init.readable writable X86_64RegAllocLinkedSem.raDefaultHavoc steps
                    (mkInitialRAState init stackLim init.mem0) 0 = some (postS, totalInsns) := by
                  simpa using execRALinkedInclusive_singleton_to_runDet_local hIfaces hinc hpost.1 0
                have hrunFuel : ∃ sF, X86_64RegAllocLinkedSem.runRALinkedDet
                    (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee]).flatten
                    [ic.callee] hIface1 init.readable writable X86_64RegAllocLinkedSem.raDefaultHavoc fuel
                    (mkInitialRAState init stackLim init.mem0) = some sF := by
                  dsimp only [selfLc, X86_64RegAllocLinkedSem.execRALinkedCalleeFn] at hex
                  cases hr : X86_64RegAllocLinkedSem.runRALinkedDet
                      (X86_64RegAllocLinkedSem.emitRALinkedImageChunks prog plan [ic.callee]).flatten
                      [ic.callee] hIface1 init.readable writable X86_64RegAllocLinkedSem.raDefaultHavoc fuel
                      (mkInitialRAState init stackLim init.mem0) with
                  | none => rw [hr] at hex; cases hex
                  | some sF => exact ⟨sF, rfl⟩
                obtain ⟨sF, hsF⟩ := hrunFuel
                have hleFuel : steps ≤ fuel :=
                  execRALinked_singleton_fuel_ge_local hIface1 hexRA hpost.1 fuel sF hsF
                have hrunAtFuel := runRALinkedInclusiveDet_fuel_mono_local steps fuel
                  (mkInitialRAState init stackLim init.mem0) 0 (postS, totalInsns) hleFuel hrunInc
                refine ⟨totalInsns, ?_, ?_, ?_⟩
                · simp only [X86_64InclusiveAccounting.execRALinkedInclusiveInsnsFn, selfLc,
                    hrunAtFuel, Option.map_some]
                · simp only [X86_64InclusiveAccounting.retInstructionCost, wrapperNonCallInsns] at hTotEq ⊢
                  omega
                · simp only [wrapperNonCallInsns] at hleBnd ⊢; omega
              have hSelfLeak : CalleeLeakageContractHolds (mkWrapperLiftedObserver ic obs stackLim)
                  selfLc childSlot.leakageReq :=
                wrapper_lifted_observer_holds rfl htake hLeakName hLeakArity hLeakExtra
                  hPc hBr hMem hLeak
              refine ⟨rfl, rfl, rfl, hSelfStkLe, ?_, ?_, hSelfIncIface,
                rfl, rfl, rfl, rfl, hSelfLeak⟩
              · intro a0 a1 a2 a3 m
                simp only [List.foldr_cons, List.foldr_nil, Nat.add_zero]
                omega
              · intro a0 a1 a2 a3 m1 m2
                simp only [hMemIndep a0 a1 a2 a3 m1 m2] }

/-! ### 6.4b Real Code-Backed Depth-2 Call DAGs:
    1. `cksumDepth2Dag`: `outerCksumDagCaller -> midCksumDagCaller -> certRfc1071`
    2. `scannerDagWithBase`: `scannerOuterDagCaller -> scannerMidDagCaller -> certK1Base`,
       swapping leaf `[0, 0]` (`k1Base 101 B -> k1Fast 69 B -> k1Avx2 231 B`) with ZERO re-proof! -/

/-- Abstract `CalleeSlotSpec` for `rfc1071_cksum_u8` (`maxStack = 0`, `maxCodeBytes = 65536`). -/
def rfc1071Slot : CalleeSlotSpec where
  targetOff    := 128
  contract     := X86_64CallLinkSem.rfc1071CksumU8Contract
  maxStack     := 0
  maxCodeBytes := 65536
  leakageReq   := outerCksumCalleeLeakContract
  boundFn      := (rfc1071InclusiveCallee 128).inclusiveBoundFn

private theorem outerCksumCtInv_spills0 :
    ∀ p t, (p, t) ∈ NobleE2ESpecToBytes.outerCksumCtInv → t.spills = 0 := by
  intro p t hmem
  simp only [NobleE2ESpecToBytes.outerCksumCtInv, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

private theorem outerCksumCtInv_pcs :
    ∀ p t, (p, t) ∈ NobleE2ESpecToBytes.outerCksumCtInv →
      p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 7 ∨ p = 10 ∨ p = 13 ∨ p = 16 ∨ p = 19 ∨ p = 24 ∨ p = 27 ∨ p = 30 ∨ p = 31 := by
  intro p t hmem
  simp only [NobleE2ESpecToBytes.outerCksumCtInv, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

private theorem outerCksumCtInv_call19 :
    ∀ t, (19, t) ∈ NobleE2ESpecToBytes.outerCksumCtInv →
      NobleLeakageContract.callSiteCompatible
        (NobleLeakageContract.callerArgSecrecyFromTaint fullCtObserverName t DeclassificationPolicy.none)
        outerCksumCalleeLeakContract = true := by
  intro t hmem
  simp only [NobleE2ESpecToBytes.outerCksumCtInv, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
    ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · decide
  · cases h
  · cases h
  · cases h
  · cases h

private theorem outerCksumEntryTaint_pub :
    ∀ (init1 init2 : MemAbiInitState) (lim : Nat) (stk1 stk2 : Mem),
      outerCksumCalleeLeakContract.pubEq init1 init2 →
      NobleWholeProtocolCryptoByteProof.CtTaintAgree NobleE2ESpecToBytes.outerCksumEntryTaint
        (mkInitialRAState init1 lim stk1) (mkInitialRAState init2 lim stk2) := by
  intro init1 init2 lim stk1 stk2 hPub
  have hrsp := hPub.1
  have hrdi : init1.rdi = init2.rdi := by simpa [NobleLeakageContract.abiArgAt] using hPub.2.2.1 0 (by decide) rfl
  have hrsi : init1.rsi = init2.rsi := by simpa [NobleLeakageContract.abiArgAt] using hPub.2.2.1 1 (by decide) rfl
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

/-- **REAL Code-Backed `DagCallerModule` #1 (`midCksumDagCaller`):**
Real 32-byte x86-64 `midCksumProg` calling any certified `rfc1071_cksum_u8` leaf at offset 128. -/
noncomputable def midCksumDagCaller : DagCallerModule :=
  mkVerifiedWrapperDagCaller
    "midCksum" X86_64InclusiveAccounting.midCksumHash 128
    X86_64InclusiveAccounting.midCksumProg
    rfc1071Slot
    NobleE2ESpecToBytes.outerCksumCtInv
    NobleE2ESpecToBytes.outerCksumEntryTaint
    rfl rfl rfl (by decide) rfl rfl rfl
    (Or.inl rfl)
    (by decide)
    outerCksumCtInv_spills0
    outerCksumCtInv_call19
    outerCksumCtInv_pcs
    outerCksumEntryTaint_pub

/-- Abstract `CalleeSlotSpec` for `outerCksumDagCaller`'s call to `midCksumDagCaller`
(`maxStack = 16`, `maxCodeBytes = 65664`). -/
noncomputable def midCksumDagSlot : CalleeSlotSpec where
  targetOff    := 128
  contract     := midCksumDagCaller.selfContract
  maxStack     := 16
  maxCodeBytes := 65664
  leakageReq   := outerCksumCalleeLeakContract
  boundFn      := fun rdi rsi rdx rcx mem =>
    wrapperNonCallInsns + 1 + rfc1071Slot.boundFn rdi rsi rdx rcx mem

/-- **REAL Code-Backed `DagCallerModule` #2 (`outerCksumDagCaller`):**
Real 32-byte x86-64 `outerCksumProg` calling any certified `midCksum` sub-DAG at offset 128. -/
noncomputable def outerCksumDagCaller : DagCallerModule :=
  mkVerifiedWrapperDagCaller
    "outerCksum" "outer_cksum_dag_hash_v1" 128
    outerCksumProg
    midCksumDagSlot
    NobleE2ESpecToBytes.outerCksumCtInv
    NobleE2ESpecToBytes.outerCksumEntryTaint
    rfl rfl rfl (by decide) rfl rfl rfl
    (Or.inr rfl)
    (by decide)
    outerCksumCtInv_spills0
    outerCksumCtInv_call19
    outerCksumCtInv_pcs
    outerCksumEntryTaint_pub

/-- **Concrete Real Depth-2 Verified Checksum Call DAG (`cksumDepth2Dag`):**
`outerCksumDagCaller (32 B prefix) -> midCksumDagCaller (32 B prefix) -> certRfc1071 (188 B)`.
Total composed linked x86-64 image = `128 + 128 + 188 = 444 B` of real verified machine code! -/
noncomputable def cksumDepth2Dag : CallDagCert :=
  .node outerCksumDagCaller [.node midCksumDagCaller [.leaf (certRfc1071 128)]]

theorem cksumDepth2Dag_valid :
    CallDagValid nobleBaseStore cksumDepth2Dag ∧
    (∃ ic obs, DagRealInterface cksumDepth2Dag ic obs) := by
  have hLeaf : CallDagValid nobleBaseStore (.leaf (certRfc1071 128)) := by
    unfold CallDagValid; exact cert_valid_of_mem (List.mem_cons_self ..)
  have hMidMatch : DagMatchesSlot rfc1071Slot (.leaf (certRfc1071 128)) := by
    simp only [DagMatchesSlot, CallDagCert.topTargetOff, CallDagCert.topContract,
      CallDagCert.topContractId, CallDagCert.topStack, CallDagCert.topCodeCap,
      CallDagCert.topBound, CallDagCert.topLeakage]
    exact ⟨rfl, rfl, rfl, Nat.le_refl 0, Nat.le_refl 65536,
      leakagePolicyCompatible_refl _ (by decide), fun _ _ h => h, fun _ _ _ _ _ => Nat.le_refl _⟩
  have hMidVal : CallDagValid nobleBaseStore (.node midCksumDagCaller [.leaf (certRfc1071 128)]) := by
    unfold CallDagValid
    refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hi : i = 0 := by simp at h1; omega
    subst hi; exact ⟨hMidMatch, hLeaf⟩
  have hOuterMatch : DagMatchesSlot midCksumDagSlot (.node midCksumDagCaller [.leaf (certRfc1071 128)]) := by
    simp only [DagMatchesSlot, CallDagCert.topTargetOff, CallDagCert.topContract,
      CallDagCert.topContractId, CallDagCert.topStack, CallDagCert.topCodeCap,
      CallDagCert.topBound, CallDagCert.topLeakage]
    refine ⟨rfl, rfl, rfl, ?_, ?_,
      leakagePolicyCompatible_refl _ (by decide), fun _ _ h => h, ?_⟩
    · simp only [CallDagCert.topStack, midCksumDagCaller, mkVerifiedWrapperDagCaller, midCksumDagSlot,
        List.foldr_cons, List.foldr_nil, Nat.max_eq_left (Nat.zero_le _), certRfc1071]
      omega
    · simp only [CallDagCert.topCodeCap, midCksumDagCaller, mkVerifiedWrapperDagCaller, midCksumDagSlot,
        List.foldr_cons, List.foldr_nil, Nat.add_zero, certRfc1071]
      omega
    · intro rdi rsi rdx rcx mem
      simp only [CallDagCert.topBound, midCksumDagCaller, mkVerifiedWrapperDagCaller,
        List.foldr_cons, List.foldr_nil, Nat.add_zero, midCksumDagSlot, rfc1071Slot,
        certRfc1071, rfc1071InclusiveCallee, wrapperNonCallInsns]
      omega
  have hRootVal : CallDagValid nobleBaseStore cksumDepth2Dag := by
    unfold CallDagValid
    refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hi : i = 0 := by simp at h1; omega
    subst hi; exact ⟨hOuterMatch, hMidVal⟩
  exact ⟨hRootVal, callDagValid_derives_real_interface cksumDepth2Dag hRootVal⟩

/-- Abstract `CalleeSlotSpec` for the byte-class scanner family (`k1Base`, `k1Fast`, `k1Avx2`):
`maxStack = 8`, `maxCodeBytes = 65536`, honest secret-memory CT (`byteClassScannerLeakContract`). -/
def k1ScannerSlot : CalleeSlotSpec where
  targetOff    := 128
  contract     := byteClassScannerContract byteClassScannerContractHash
  maxStack     := 8
  maxCodeBytes := 65536
  leakageReq   := byteClassScannerLeakContract
  boundFn      := (byteClassScannerContract byteClassScannerContractHash).calleeStepBound

def scannerMidHash : String :=
  "9f2c71a4e5b8d0361c4f9a2e7b5d8031c6e4a9f2b7d10358e9a4c2f6b8d01735"

def scannerOuterHash : String :=
  "1a8d4f2c9e6b3057d1f8a4c2e9b60375a1d8f4c2e9b60375c4a8d2f1e9b60375"

def scannerMidProg : X86_64StoreWorldSem.StoreWorldProg where
  numSlots   := 5
  frameBytes := 40
  retSlot    := 4
  body       := .callSW 4 0 byteClassScannerContractHash [0, 1, 2]

def scannerOuterProg : X86_64StoreWorldSem.StoreWorldProg where
  numSlots   := 5
  frameBytes := 40
  retSlot    := 4
  body       := .callSW 4 0 scannerMidHash [0, 1, 2]

/-- CT invariant for 3-public-arg (`rdi, rsi, rdx, rsp`) secret-memory wrapper (`scannerMid` / `scannerOuter`). -/
def scannerWrapperEntryTaint : NobleWholeProtocolCryptoByteProof.CtTaint :=
  ⟨0x00d4, 0x0000, false⟩

def scannerWrapperCtInv : NobleWholeProtocolCryptoByteProof.CtInv :=
  [(0,  ⟨0x00d4, 0x0000, false⟩),
   (1,  ⟨0x00d4, 0x0000, false⟩),
   (4,  ⟨0x01d4, 0x0000, false⟩),
   (7,  ⟨0x03d4, 0x0000, false⟩),
   (10, ⟨0x07d4, 0x0000, false⟩),
   (13, ⟨0x07d4, 0x0000, false⟩),
   (16, ⟨0x07d4, 0x0000, false⟩),
   (19, ⟨0x07d4, 0x0000, false⟩),
   (24, ⟨0x0010, 0x0000, false⟩),
   (27, ⟨0x0010, 0x0000, false⟩),
   (30, ⟨0x0010, 0x0000, false⟩),
   (31, ⟨0x0010, 0x0000, false⟩)]

private theorem scannerWrapperCtInv_spills0 :
    ∀ p t, (p, t) ∈ scannerWrapperCtInv → t.spills = 0 := by
  intro p t hmem
  simp only [scannerWrapperCtInv, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

private theorem scannerWrapperCtInv_pcs :
    ∀ p t, (p, t) ∈ scannerWrapperCtInv →
      p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 7 ∨ p = 10 ∨ p = 13 ∨ p = 16 ∨ p = 19 ∨ p = 24 ∨ p = 27 ∨ p = 30 ∨ p = 31 := by
  intro p t hmem
  simp only [scannerWrapperCtInv, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp

private theorem scannerWrapperCtInv_call19 :
    ∀ t, (19, t) ∈ scannerWrapperCtInv →
      NobleLeakageContract.callSiteCompatible
        (NobleLeakageContract.callerArgSecrecyFromTaint fullCtObserverName t DeclassificationPolicy.none)
        byteClassScannerLeakContract = true := by
  intro t hmem
  simp only [scannerWrapperCtInv, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with
    ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
    ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · cases h
  · decide
  · cases h
  · cases h
  · cases h
  · cases h

private theorem scannerWrapperEntryTaint_pub :
    ∀ (init1 init2 : MemAbiInitState) (lim : Nat) (stk1 stk2 : Mem),
      byteClassScannerLeakContract.pubEq init1 init2 →
      NobleWholeProtocolCryptoByteProof.CtTaintAgree scannerWrapperEntryTaint
        (mkInitialRAState init1 lim stk1) (mkInitialRAState init2 lim stk2) := by
  intro init1 init2 lim stk1 stk2 hPub
  have hrsp := hPub.1
  have hrdi : init1.rdi = init2.rdi := by simpa [NobleLeakageContract.abiArgAt] using hPub.2.2.1 0 (by decide) rfl
  have hrsi : init1.rsi = init2.rsi := by simpa [NobleLeakageContract.abiArgAt] using hPub.2.2.1 1 (by decide) rfl
  have hrdx : init1.rdx = init2.rdx := by simpa [NobleLeakageContract.abiArgAt] using hPub.2.2.1 2 (by decide) rfl
  refine ⟨fun r hr => ?_,
    fun i hi hsp => by simp [scannerWrapperEntryTaint,
      NobleWholeProtocolCryptoByteProof.CtTaint.spillPub, hi] at hsp,
    fun hfl => by simp [scannerWrapperEntryTaint] at hfl⟩
  cases r with
  | rdi => exact hrdi
  | rsi => exact hrsi
  | rdx => exact hrdx
  | rsp => exact hrsp
  | rax | rcx | rbx | rbp | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15 =>
    exfalso; revert hr; decide

/-- **REAL Code-Backed `DagCallerModule` #3 (`scannerMidDagCaller`):**
Real 32-byte x86-64 caller `scannerMidProg` invoking ANY certified byte-class scanner leaf
(`k1Base` 101 B, `k1Fast` 69 B, `k1Avx2` 231 B, or any future scanner!) at offset 128. -/
noncomputable def scannerMidDagCaller : DagCallerModule :=
  mkVerifiedWrapperDagCaller
    "scannerMid" scannerMidHash 128
    scannerMidProg
    k1ScannerSlot
    scannerWrapperCtInv
    scannerWrapperEntryTaint
    rfl rfl rfl (by decide) rfl rfl rfl
    (Or.inr rfl)
    (by decide)
    scannerWrapperCtInv_spills0
    scannerWrapperCtInv_call19
    scannerWrapperCtInv_pcs
    scannerWrapperEntryTaint_pub

/-- Abstract `CalleeSlotSpec` for `scannerOuter`'s call to `scannerMid` (`maxStack = 24`,
`maxCodeBytes = 65664`). -/
noncomputable def scannerMidSlot : CalleeSlotSpec where
  targetOff    := 128
  contract     := scannerMidDagCaller.selfContract
  maxStack     := 24
  maxCodeBytes := 65664
  leakageReq   := byteClassScannerLeakContract
  boundFn      := fun rdi rsi rdx rcx mem =>
    wrapperNonCallInsns + 1 + k1ScannerSlot.boundFn rdi rsi rdx rcx mem

/-- **REAL Code-Backed `DagCallerModule` #4 (`scannerOuterDagCaller`):**
Real 32-byte x86-64 root caller `scannerOuterProg` invoking ANY certified `scannerMid` sub-DAG
at offset 128 — NEVER sees the leaf scanner (`k1Base`/`k1Fast`/`k1Avx2`)! -/
noncomputable def scannerOuterDagCaller : DagCallerModule :=
  mkVerifiedWrapperDagCaller
    "scannerOuter" scannerOuterHash 128
    scannerOuterProg
    scannerMidSlot
    scannerWrapperCtInv
    scannerWrapperEntryTaint
    rfl rfl rfl (by decide) rfl rfl rfl
    (Or.inr rfl)
    (by decide)
    scannerWrapperCtInv_spills0
    scannerWrapperCtInv_call19
    scannerWrapperCtInv_pcs
    scannerWrapperEntryTaint_pub

/-- **Concrete Real Code-Backed Depth-2 Scanner Call DAG (`scannerDagWithBase`):**
`scannerOuterDagCaller (32 B prefix) -> scannerMidDagCaller (32 B prefix) -> certK1Base (101 B)`. -/
noncomputable def scannerDagWithBase : CallDagCert :=
  .node scannerOuterDagCaller [.node scannerMidDagCaller [.leaf (certK1Base 128)]]

theorem scannerDagWithBase_valid : CallDagValid nobleBaseStore scannerDagWithBase := by
  have hLeaf : CallDagValid nobleBaseStore (.leaf (certK1Base 128)) := by
    unfold CallDagValid; exact cert_valid_of_mem (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hMidMatch : DagMatchesSlot k1ScannerSlot (.leaf (certK1Base 128)) := by
    simp only [DagMatchesSlot, CallDagCert.topTargetOff, CallDagCert.topContract,
      CallDagCert.topContractId, CallDagCert.topStack, CallDagCert.topCodeCap,
      CallDagCert.topBound, CallDagCert.topLeakage]
    exact ⟨rfl, rfl, rfl, Nat.le_refl 8, Nat.le_refl 65536,
      leakagePolicyCompatible_refl _ (by decide), fun _ _ h => h, fun _ _ _ _ _ => Nat.le_refl _⟩
  have hMidVal : CallDagValid nobleBaseStore (.node scannerMidDagCaller [.leaf (certK1Base 128)]) := by
    unfold CallDagValid
    refine ⟨rfl, fun i h1 h2 => ?_⟩
    have hi : i = 0 := by simp at h1; omega
    subst hi; exact ⟨hMidMatch, hLeaf⟩
  have hOuterMatch : DagMatchesSlot scannerMidSlot (.node scannerMidDagCaller [.leaf (certK1Base 128)]) := by
    simp only [DagMatchesSlot, CallDagCert.topTargetOff, CallDagCert.topContract,
      CallDagCert.topContractId, CallDagCert.topStack, CallDagCert.topCodeCap,
      CallDagCert.topBound, CallDagCert.topLeakage]
    refine ⟨rfl, rfl, rfl, ?_, ?_,
      leakagePolicyCompatible_refl _ (by decide), fun _ _ h => h, ?_⟩
    · simp only [CallDagCert.topStack, scannerMidDagCaller, mkVerifiedWrapperDagCaller, scannerMidSlot,
        List.foldr_cons, List.foldr_nil, Nat.max_eq_left (Nat.zero_le _), certK1Base]
      omega
    · simp only [CallDagCert.topCodeCap, scannerMidDagCaller, mkVerifiedWrapperDagCaller, scannerMidSlot,
        List.foldr_cons, List.foldr_nil, Nat.add_zero, certK1Base]
      omega
    · intro rdi rsi rdx rcx mem
      simp only [CallDagCert.topBound, scannerMidDagCaller, mkVerifiedWrapperDagCaller,
        List.foldr_cons, List.foldr_nil, Nat.add_zero, scannerMidSlot, certK1Base,
        k1BaseInclusiveCallee, k1ScannerSlot, wrapperNonCallInsns]
      omega
  unfold CallDagValid
  refine ⟨rfl, fun i h1 h2 => ?_⟩
  have hi : i = 0 := by simp at h1; omega
  subst hi; exact ⟨hOuterMatch, hMidVal⟩

/-- **Concrete Real Code-Backed Depth-2 Zero-Reproof DAG Substitution
(`concrete_depth2_dag_zero_reproof_swap_base_fast_avx2`):**
Starting from `scannerDagWithBase` (`scannerOuter -> scannerMid -> k1Base` 101 B, valid in
`nobleBaseStore`), swaps leaf `[0, 0]` TWICE via `proof_chain_zero_reproof_swap` +
`proof_chain_zero_reproof_swap_node_exec_ct`:
1. `k1Base (101 B)` → `k1Fast (69 B)` (different binary size, `-32 B`, same contract),
2. `k1Fast (69 B)` → `k1Avx2 (231 B)` (AVX2 YMM ISA, `+162 B`, same contract),
with **ZERO re-proof of `scannerOuterDagCaller` or `scannerMidDagCaller`**, preserving
`CallDagValid`, `DagRefines`, real derived `DagRealInterface` (real machine bytes, real
`InclusiveCalleeInterface`, real instruction-derived `CalleeLeakageContractHolds`), AND real root
`validateRALinked` + `ExecRALinkedInclusive` + `LinkedPost` + `ComposedLeakageEnv` +
`composed_leakage_sound`! -/
theorem concrete_depth2_dag_zero_reproof_swap_base_fast_avx2 :
    let dagFast := scannerDagWithBase.replaceAt [0, 0] (.leaf (certK1Fast 128))
    let dagAvx2 := dagFast.replaceAt [0, 0] (.leaf (certK1Avx2 128))
    CallDagValid nobleExtendedStore dagFast ∧
    DagRefines dagFast scannerDagWithBase ∧
    (∃ ic obs, DagRealInterface dagFast ic obs) ∧
    CallDagValid nobleExtendedStore dagAvx2 ∧
    DagRefines dagAvx2 dagFast ∧
    (∃ ic obs, DagRealInterface dagAvx2 ic obs) := by
  intro dagFast dagAvx2
  have hRefFast : DagRefines (.leaf (certK1Fast 128)) (.leaf (certK1Base 128)) := by
    simp only [DagRefines, CallDagCert.topTargetOff, CallDagCert.topContract,
      CallDagCert.topContractId, CallDagCert.topStack, CallDagCert.topCodeCap,
      CallDagCert.topBound, CallDagCert.topLeakage]
    exact ⟨rfl, rfl, rfl, Nat.le_refl 8, Nat.le_refl 65536,
      leakagePolicyCompatible_refl _ (by decide), fun _ _ h => h, fun _ _ _ _ _ => Nat.le_refl _⟩
  have hRefAvx2 : DagRefines (.leaf (certK1Avx2 128)) (.leaf (certK1Fast 128)) := by
    simp only [DagRefines, CallDagCert.topTargetOff, CallDagCert.topContract,
      CallDagCert.topContractId, CallDagCert.topStack, CallDagCert.topCodeCap,
      CallDagCert.topBound, CallDagCert.topLeakage]
    exact ⟨rfl, rfl, rfl, Nat.le_refl 8, Nat.le_refl 65536,
      leakagePolicyCompatible_refl _ (by decide), fun _ _ h => h, fun _ _ _ _ _ => Nat.le_refl _⟩
  have hFastValid : CallDagValid nobleExtendedStore (.leaf (certK1Fast 128)) := by
    unfold CallDagValid; exact concrete_store_extension_preserves_certs.2.2.2.2.1
  have hAvx2Valid : CallDagValid nobleExtendedStore (.leaf (certK1Avx2 128)) := by
    unfold CallDagValid; exact concrete_store_extension_preserves_certs.2.2.2.2.2
  have hSwap1 := proof_chain_zero_reproof_swap nobleExtendedStore_extends_base
    [0, 0] scannerDagWithBase (.leaf (certK1Base 128)) (.leaf (certK1Fast 128))
    scannerDagWithBase_valid rfl hFastValid hRefFast
  have hSubFast : dagFast.subDagAt [0, 0] = some (.leaf (certK1Fast 128)) := rfl
  have hSwap2 := proof_chain_zero_reproof_swap (certStore_extends_refl nobleExtendedStore)
    [0, 0] dagFast (.leaf (certK1Fast 128)) (.leaf (certK1Avx2 128))
    hSwap1.1 hSubFast hAvx2Valid hRefAvx2
  exact ⟨hSwap1.1, hSwap1.2.1, hSwap1.2.2, hSwap2.1, hSwap2.2.1, hSwap2.2.2⟩

/-! ### 6.5 Four Fail-Closed Negative Controls -/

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
  targetOff    := 128
  contract     := byteClassScannerContract byteClassScannerContractHash
  maxStack     := 0
  maxCodeBytes := 65536
  leakageReq   := byteClassScannerLeakContract
  boundFn      := (byteClassScannerContract byteClassScannerContractHash).calleeStepBound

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

/-- **Negative Control 4 (`neg_forged_empty_node_and_uncertified_leaf_rejected`):**
Fail-closed structural rejection on the real code-backed `CallDagCert`:
1. Every `DagCallerModule` is structurally non-empty (`callerPrefixBytes ≠ [] ∧ childSlots ≠ []`),
2. Any forged internal node with empty child list `.node mod []` is REJECTED (`¬ CallDagValid store (.node mod [])`),
3. Any uncertified leaf `cert ∉ store.entries` is REJECTED (`¬ CallDagValid store (.leaf cert)`),
4. Swapping a mismatched contract leaf (`certRfc1071 128`) into depth-2 `scannerDagWithBase` at
   path `[0, 0]` is REJECTED (`¬ CallDagValid nobleExtendedStore (scannerDagWithBase.replaceAt [0, 0] (.leaf (certRfc1071 128)))`)! -/
theorem neg_forged_empty_node_and_uncertified_leaf_rejected
    (store : CertStore) (mod : DagCallerModule) (cert : ProofChainCert)
    (hNotMem : cert ∉ store.entries) :
    (mod.callerPrefixBytes ≠ [] ∧ mod.childSlots ≠ []) ∧
    ¬ CallDagValid store (.node mod []) ∧
    ¬ CallDagValid store (.leaf cert) ∧
    ¬ CallDagValid nobleExtendedStore
        (scannerDagWithBase.replaceAt [0, 0] (.leaf (certRfc1071 128))) := by
  refine ⟨⟨mod.callerPrefixNonEmpty, mod.childSlotsNonEmpty⟩, ?_, ?_, ?_⟩
  · intro hval
    unfold CallDagValid at hval
    have hnil : mod.childSlots = [] := List.eq_nil_of_length_eq_zero hval.1.symm
    exact mod.childSlotsNonEmpty hnil
  · intro hval
    unfold CallDagValid at hval
    exact hNotMem hval.1
  · intro hval
    have hRep : scannerDagWithBase.replaceAt [0, 0] (.leaf (certRfc1071 128)) =
        .node scannerOuterDagCaller [.node scannerMidDagCaller [.leaf (certRfc1071 128)]] := rfl
    rw [hRep] at hval
    unfold CallDagValid at hval
    have h1 : 0 < scannerOuterDagCaller.childSlots.length := hval.1 ▸ (by decide : 0 < 1)
    have h0 := (hval.2 0 (by decide) h1).2
    unfold CallDagValid at h0
    have h2 : 0 < scannerMidDagCaller.childSlots.length := h0.1 ▸ (by decide : 0 < 1)
    have hMatch := (h0.2 0 (by decide) h2).1
    have hEqHash : X86_64CallLinkSem.rfc1071CksumU8DefaultHash = byteClassScannerContractHash := by
      have h := hMatch.2.1
      simpa [CallDagCert.topContractId, certRfc1071, scannerMidDagCaller,
        mkVerifiedWrapperDagCaller, k1ScannerSlot, byteClassScannerContract] using h
    have hNe : X86_64CallLinkSem.rfc1071CksumU8DefaultHash ≠ byteClassScannerContractHash := by decide
    exact hNe hEqHash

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
1. Real 4-stage vertical chain on `mem_fill` (`probeRegs 4#64`, 47 B, `≤ 216` insns) WITH exact
   `memFillSpec` fill-byte & preservation postconditions transported to the final x86-64 memory,
2. Incremental store extension (`nobleBaseStore ⊆ nobleExtendedStore`) preserving all cached certs,
3. Real code-backed depth-2 `cksumDepth2Dag` (`outerCksum -> midCksum -> rfc1071_cksum_u8`) valid
   with derived `DagRealInterface`,
4. Real code-backed depth-2 zero-reproof DAG swap (`scannerOuter -> scannerMid -> k1Base 101 B →
   k1Fast 69 B → k1Avx2 231 B`) valid with derived `DagRealInterface`,
5. Fail-closed negative controls (mismatched contract, stack overrun, forged empty/wrong-contract DAG)! -/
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
      (∀ i, i < 4 →
        unifiedToHeapMem a.sp NoblePilot.MemFill.layout.frame mem0 stFin.base.mem
          (regs .rsi + NobleNative.w i) = (regs .rcx &&& 0xff#64).toNat.toUInt8) ∧
      memFramePreserved mem0 (unifiedToHeapMem a.sp NoblePilot.MemFill.layout.frame mem0 stFin.base.mem)
        (regionsWritable a.regions)) ∧
    CertValidIn nobleExtendedStore (certRfc1071 128) ∧
    CertValidIn nobleExtendedStore certMidCksum ∧
    CertValidIn nobleExtendedStore certClCallee ∧
    CallDagValid nobleBaseStore cksumDepth2Dag ∧
    CallDagValid nobleExtendedStore
      ((scannerDagWithBase.replaceAt [0, 0] (.leaf (certK1Fast 128))).replaceAt [0, 0]
        (.leaf (certK1Avx2 128))) ∧
    certMatchesSlot k1ScannerSlot (certRfc1071 128) = false ∧
    certMatchesSlot tightZeroStackScannerSlot (certK1Base 128) = false := by
  intro regs a mem0 bytes st0
  have hv := memFillProbe_valid_chain stackMem0
  have hcm : CallMem a mem0 := memOf_callMem hv
  obtain ⟨stFin, insns, htrS, htrInc, hCost, _, hrax, _, hFill, _, _, hFrame, _⟩ :=
    memFill4StageChain_preserves_memFillSpec havoc hv (by decide) (by decide) hcm
  have h4 : (regs .rdx).toNat = 4 := by decide
  have hInsLe : insns ≤ 216 := by
    rw [h4] at hCost; omega
  have hFill4 : ∀ i, i < 4 →
      unifiedToHeapMem a.sp NoblePilot.MemFill.layout.frame mem0 stFin.base.mem
        (regs .rsi + NobleNative.w i) = (regs .rcx &&& 0xff#64).toNat.toUInt8 := by
    intro i hi
    exact hFill i (by rw [h4]; exact hi)
  exact ⟨⟨stFin, insns, htrS, htrInc, hInsLe, hrax, hFill4, hFrame⟩,
    concrete_store_extension_preserves_certs.1,
    concrete_store_extension_preserves_certs.2.2.1,
    concrete_store_extension_preserves_certs.2.2.2.1,
    cksumDepth2Dag_valid.1,
    concrete_depth2_dag_zero_reproof_swap_base_fast_avx2.2.2.2.1,
    neg_swap_mismatched_contractId_rejected.1,
    neg_swap_stack_budget_exceeded_rejected.1⟩

end NobleProofChainAlgebra

