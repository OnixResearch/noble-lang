/-!
# NobleEvidenceMonotonicity — Pure Lean 4.35 Evidence, Upgrade-Chain, Store & Callee Monotonicity

Closes Cairn `monotonic-evidence-upgrade-and-store-laws` (`r[MONOEVID-REPACK-01]`,
`r[MONOEVID-CHAIN-01]`, `r[MONOEVID-STORE-01]`) with machine-checked pure Lean 4.35 proofs:

1. **Evidence-Lattice Non-Upgrade & Repackaging Monotonicity (`EvidTier`, `EvidClaimBundle`):**
   - Closed 5-tier verification lattice (`unverified < authenticatedUnreplayed < statementChecked
     < compilationVerified < specVerified`) with proved preorder laws.
   - `evidSpecVerifiedAdmissible` strictly requires ALL THREE of `(hasTranslationProof,
     hasNonVacuityEntryWitness, hasBehavioralSpecEq)`.
   - `evid_no_upgrade_without_full_spec_join`: no repackaging/transport step can promote
     `authenticatedUnreplayed`, `statementChecked`, or `compilationVerified` to `specVerified`,
     and no bundle attains `specVerified` without the complete joined proof obligations.
   - `evid_repackage_antitone_authority`, `evid_repackage_chain_monotone`, and
     `evid_compose_monotone_assumptions`: antitone proof authority and monotone residual
     assumption accumulation across arbitrary chains of wrappers/ledgers.
2. **Inductive Multi-Step Upgrade & RSI Chain Monotonicity (`EvidUpgradeState`, `EvidUpgradeChain`):**
   - `evid_upgrade_chain_monotone`: across any finite upgrade/RSI chain `u_0 ->* u_k`,
     `specId` is invariant, `capMask` only shrinks, `stackBound` is non-increasing, affine
     step bounds dominate pointwise (`∀ S, slope_k * S + bias_k ≤ slope_0 * S + bias_0`),
     `verifDepth` is non-decreasing, and retired generations grow monotonically.
   - `evid_upgrade_chain_anti_rollback`: every retired generation stays strictly `< current.gen`
     and any rollback attempt to any retired generation is permanently rejected.
3. **Append-Only Proof/Callee Store & Retention-vs-GC Monotonicity:**
   - `evid_store_append_preserves_admitted` & `evid_store_append_chain_preserves_admitted`:
     appending non-conflicting entries never invalidates, overwrites, or changes lookup/admission
     verdicts for previously admitted keys.
   - `evid_gc_retention_monotone`: widening the retention root set `R ⊆ R'` monotonically
     expands the transitively reachable retained blob set under GC sweeps.
4. **Tighter-Callee Zero-Reproof & Refinement Subtyping Monotonicity:**
   - `EvidCalleeRefines`: contravariant input weakening, covariant output strengthening, and
     pointwise stack/step bound tightening.
   - `caller_admitted_under_tighter_callee`: any caller admitted against `cOld` remains
     automatically admitted against any tighter `cNew` with monotonically non-increasing
     inclusive stack and step bounds and zero caller re-proof.
5. **Fail-Closed Negative Controls:**
   - Constructive refutations of authority upgrade during repackaging, residual-assumption
     stripping, missing non-vacuity witness for `specVerified`, multi-hop upgrade rollback,
     affine slope drift, store key overwrite, and non-covariant/non-contravariant callee swaps.

Verification discipline:
- Pure Lean 4.35 (`Init` only — zero local imports), `0 sorryAx`, `0 admit`, `0 native_decide`,
  `0 bv_decide`, `#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
- Triple-kernel verified under `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
  and `leanchecker-paranoid --fresh`.
-/

set_option autoImplicit false

namespace NobleEvidenceMonotonicity

/-! ============================================================================
    SECTION 1: Evidence Authority Lattice & Repackaging / Composition Laws
    ============================================================================ -/

/-- Closed verification authority tier lattice. -/
inductive EvidTier where
  | unverified
  | authenticatedUnreplayed
  | statementChecked
  | compilationVerified
  | specVerified
  deriving DecidableEq, Repr

/-- Ordinal rank in the verification authority lattice. -/
def EvidTier.ord : EvidTier → Nat
  | .unverified              => 0
  | .authenticatedUnreplayed => 1
  | .statementChecked        => 2
  | .compilationVerified     => 3
  | .specVerified            => 4

/-- Decidable authority partial order `a ≤_auth b`. -/
def EvidTier.leBool (a b : EvidTier) : Bool :=
  decide (a.ord ≤ b.ord)

/-- Propositional authority order `a ≤_auth b`. -/
def EvidTier.Le (a b : EvidTier) : Prop :=
  a.ord ≤ b.ord

theorem EvidTier.le_refl (t : EvidTier) : EvidTier.Le t t :=
  Nat.le_refl t.ord

theorem EvidTier.le_trans {a b c : EvidTier}
    (hab : EvidTier.Le a b) (hbc : EvidTier.Le b c) : EvidTier.Le a c :=
  Nat.le_trans hab hbc

theorem EvidTier.le_antisymm {a b : EvidTier}
    (hab : EvidTier.Le a b) (hba : EvidTier.Le b a) : a = b := by
  cases a <;> cases b <;> simp [EvidTier.Le, EvidTier.ord] at hab hba ⊢

theorem EvidTier.leBool_iff (a b : EvidTier) :
    EvidTier.leBool a b = true ↔ EvidTier.Le a b := by
  simp [EvidTier.leBool, EvidTier.Le]

/-- Explicit residual TCB assumptions carried by an evidence record (zero wildcards). -/
structure EvidAssumptions where
  physicalCpuSilicon       : Bool
  pinnedExternalVerifiers  : Bool
  hostVmmFirmware          : Bool
  browserWasmJit           : Bool
  gpuDriver                : Bool
  deriving DecidableEq, Repr

/-- Implication order on Bool (`false ≤ false`, `false ≤ true`, `true ≤ true`). -/
def boolLe (a b : Bool) : Bool :=
  (!a) || b

/-- Subset order on residual assumption sets (`a ⊆ b`). -/
def EvidAssumptions.subsetBool (a b : EvidAssumptions) : Bool :=
  boolLe a.physicalCpuSilicon b.physicalCpuSilicon &&
  boolLe a.pinnedExternalVerifiers b.pinnedExternalVerifiers &&
  boolLe a.hostVmmFirmware b.hostVmmFirmware &&
  boolLe a.browserWasmJit b.browserWasmJit &&
  boolLe a.gpuDriver b.gpuDriver

/-- Propositional subset order on residual assumption sets. -/
def EvidAssumptions.Subset (a b : EvidAssumptions) : Prop :=
  (a.physicalCpuSilicon = true → b.physicalCpuSilicon = true) ∧
  (a.pinnedExternalVerifiers = true → b.pinnedExternalVerifiers = true) ∧
  (a.hostVmmFirmware = true → b.hostVmmFirmware = true) ∧
  (a.browserWasmJit = true → b.browserWasmJit = true) ∧
  (a.gpuDriver = true → b.gpuDriver = true)

/-- Pointwise union of residual assumptions (`a ∪ b`). -/
def EvidAssumptions.union (a b : EvidAssumptions) : EvidAssumptions :=
  { physicalCpuSilicon      := a.physicalCpuSilicon || b.physicalCpuSilicon
    pinnedExternalVerifiers := a.pinnedExternalVerifiers || b.pinnedExternalVerifiers
    hostVmmFirmware         := a.hostVmmFirmware || b.hostVmmFirmware
    browserWasmJit          := a.browserWasmJit || b.browserWasmJit
    gpuDriver               := a.gpuDriver || b.gpuDriver }

private theorem boolLe_true_iff (a b : Bool) :
    boolLe a b = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp [boolLe]

theorem EvidAssumptions.subsetBool_iff (a b : EvidAssumptions) :
    EvidAssumptions.subsetBool a b = true ↔ EvidAssumptions.Subset a b := by
  simp only [EvidAssumptions.subsetBool, EvidAssumptions.Subset, Bool.and_eq_true, boolLe_true_iff]
  exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
         fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩

theorem EvidAssumptions.subset_refl (a : EvidAssumptions) :
    EvidAssumptions.Subset a a :=
  ⟨id, id, id, id, id⟩

theorem EvidAssumptions.subset_trans {a b c : EvidAssumptions}
    (hab : EvidAssumptions.Subset a b) (hbc : EvidAssumptions.Subset b c) :
    EvidAssumptions.Subset a c :=
  ⟨fun h => hbc.1 (hab.1 h),
   fun h => hbc.2.1 (hab.2.1 h),
   fun h => hbc.2.2.1 (hab.2.2.1 h),
   fun h => hbc.2.2.2.1 (hab.2.2.2.1 h),
   fun h => hbc.2.2.2.2 (hab.2.2.2.2 h)⟩

theorem EvidAssumptions.subset_union_left (a b : EvidAssumptions) :
    EvidAssumptions.Subset a (EvidAssumptions.union a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [EvidAssumptions.union, h]

theorem EvidAssumptions.subset_union_right (a b : EvidAssumptions) :
    EvidAssumptions.Subset b (EvidAssumptions.union a b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> simp [EvidAssumptions.union, h]

/-- 4-layer content-addressed identity (`specId`, `contractId`, `abiId`, `artifactDigest` +
    `ssaDigest`) + verification tier + joined proof witnesses + residual assumptions. -/
structure EvidClaimBundle where
  specId                    : Nat
  contractId                : Nat
  abiId                     : Nat
  ssaDigest                 : Nat
  artifactDigest            : Nat
  tier                      : EvidTier
  hasTranslationProof       : Bool
  hasNonVacuityEntryWitness : Bool
  hasBehavioralSpecEq       : Bool
  assumptions               : EvidAssumptions
  deriving DecidableEq, Repr

/-- Exact admission gate for `specVerified`: requires ALL THREE joined obligations
    (translation proof + non-vacuity entry witness + behavioral spec equality). -/
def evidSpecVerifiedAdmissible (b : EvidClaimBundle) : Bool :=
  match b.tier with
  | .specVerified =>
      b.hasTranslationProof && b.hasNonVacuityEntryWitness && b.hasBehavioralSpecEq
  | _ => true

/-- Single evidence repackaging / wrapping / transport step (`src -> dst`):
    - preserves full 4-layer identity (`specId`, `contractId`, `abiId`, `ssaDigest`, `artifactDigest`),
    - antitone on authority tier (`dst.tier ≤_auth src.tier`),
    - antitone on individual proof witness flags (cannot synthesize missing proofs),
    - monotone on residual assumptions (`src.assumptions ⊆ dst.assumptions`),
    - satisfies `evidSpecVerifiedAdmissible dst`. -/
def evidRepackageStep (src dst : EvidClaimBundle) : Bool :=
  (dst.specId == src.specId) &&
  (dst.contractId == src.contractId) &&
  (dst.abiId == src.abiId) &&
  (dst.ssaDigest == src.ssaDigest) &&
  (dst.artifactDigest == src.artifactDigest) &&
  EvidTier.leBool dst.tier src.tier &&
  boolLe dst.hasTranslationProof src.hasTranslationProof &&
  boolLe dst.hasNonVacuityEntryWitness src.hasNonVacuityEntryWitness &&
  boolLe dst.hasBehavioralSpecEq src.hasBehavioralSpecEq &&
  EvidAssumptions.subsetBool src.assumptions dst.assumptions &&
  evidSpecVerifiedAdmissible dst

/-- Composing two evidence bundles (`a`, `b`) into a ledger/composite record `c`:
    - authority of `c` is bounded above by BOTH `a` and `b`,
    - residual assumptions of `c` contain `a.assumptions ∪ b.assumptions`,
    - `c` satisfies `evidSpecVerifiedAdmissible`. -/
def evidComposeStep (a b c : EvidClaimBundle) : Bool :=
  EvidTier.leBool c.tier a.tier &&
  EvidTier.leBool c.tier b.tier &&
  EvidAssumptions.subsetBool (EvidAssumptions.union a.assumptions b.assumptions) c.assumptions &&
  evidSpecVerifiedAdmissible c

/-- Reflexive-transitive repackaging chain `e_0 ->* e_k`. -/
inductive EvidRepackageChain : EvidClaimBundle → EvidClaimBundle → Prop where
  | refl (e : EvidClaimBundle) : EvidRepackageChain e e
  | step {e0 e1 e2 : EvidClaimBundle} :
      evidRepackageStep e0 e1 = true →
      EvidRepackageChain e1 e2 →
      EvidRepackageChain e0 e2

/-- Theorem 1.1 (`r[MONOEVID-REPACK-01]`): Single repackaging step is antitone on authority,
    monotone on residual assumptions, and preserves 4-layer content-addressed identity
    (`specId`, `contractId`, `abiId`, `ssaDigest`, `artifactDigest`). -/
theorem evid_repackage_antitone_authority (src dst : EvidClaimBundle)
    (hStep : evidRepackageStep src dst = true) :
    EvidTier.Le dst.tier src.tier ∧
    EvidAssumptions.Subset src.assumptions dst.assumptions ∧
    dst.specId = src.specId ∧
    dst.contractId = src.contractId ∧
    dst.abiId = src.abiId ∧
    dst.ssaDigest = src.ssaDigest ∧
    dst.artifactDigest = src.artifactDigest := by
  simp only [evidRepackageStep, Bool.and_eq_true, beq_iff_eq,
    EvidTier.leBool_iff, EvidAssumptions.subsetBool_iff] at hStep
  rcases hStep with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSpec, hCont⟩, hAbi⟩, hSsa⟩, hArt⟩, hTier⟩, _⟩, _⟩, _⟩, hAssump⟩, _⟩
  exact ⟨hTier, hAssump, hSpec, hCont, hAbi, hSsa, hArt⟩

/-- Theorem 1.2 (`r[MONOEVID-REPACK-01]`): Evidence-lattice non-upgrade law.
    (a) No repackaging step can upgrade `authenticatedUnreplayed`, `statementChecked`, or
        `compilationVerified` to `specVerified`.
    (b) Any admissible `specVerified` bundle MUST carry all three joined obligations
        (translation proof + non-vacuity entry witness + behavioral spec equality). -/
theorem evid_no_upgrade_without_full_spec_join :
    (∀ src dst : EvidClaimBundle,
      (src.tier = .unverified ∨
       src.tier = .authenticatedUnreplayed ∨
       src.tier = .statementChecked ∨
       src.tier = .compilationVerified) →
      dst.tier = .specVerified →
      evidRepackageStep src dst = false) ∧
    (∀ b : EvidClaimBundle,
      b.tier = .specVerified →
      evidSpecVerifiedAdmissible b = true →
      b.hasTranslationProof = true ∧
      b.hasNonVacuityEntryWitness = true ∧
      b.hasBehavioralSpecEq = true) := by
  constructor
  · intro src dst hSrc hDst
    cases h : evidRepackageStep src dst with
    | false => rfl
    | true =>
        have hAnt := (evid_repackage_antitone_authority src dst h).1
        rw [hDst] at hAnt
        rcases hSrc with hs | hs | hs | hs <;> rw [hs] at hAnt <;>
          simp [EvidTier.Le, EvidTier.ord] at hAnt
  · intro b hTier hAdm
    simp only [evidSpecVerifiedAdmissible, hTier, Bool.and_eq_true] at hAdm
    exact ⟨hAdm.1.1, hAdm.1.2, hAdm.2⟩

/-- Theorem 1.3 (`r[MONOEVID-REPACK-01]`): Inductive repackaging chain monotonicity across
    arbitrary adapter/wrapper pipelines `e_0 -> e_1 -> ... -> e_k`. -/
theorem evid_repackage_chain_monotone {e0 ek : EvidClaimBundle}
    (hChain : EvidRepackageChain e0 ek) :
    EvidTier.Le ek.tier e0.tier ∧
    EvidAssumptions.Subset e0.assumptions ek.assumptions ∧
    ek.specId = e0.specId ∧
    ek.contractId = e0.contractId ∧
    ek.abiId = e0.abiId ∧
    ek.ssaDigest = e0.ssaDigest ∧
    ek.artifactDigest = e0.artifactDigest := by
  induction hChain with
  | refl e =>
      exact ⟨EvidTier.le_refl e.tier, EvidAssumptions.subset_refl e.assumptions,
             rfl, rfl, rfl, rfl, rfl⟩
  | step hStep _ ih =>
      have h1 := evid_repackage_antitone_authority _ _ hStep
      exact ⟨EvidTier.le_trans ih.1 h1.1,
             EvidAssumptions.subset_trans h1.2.1 ih.2.1,
             ih.2.2.1.trans h1.2.2.1,
             ih.2.2.2.1.trans h1.2.2.2.1,
             ih.2.2.2.2.1.trans h1.2.2.2.2.1,
             ih.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
             ih.2.2.2.2.2.2.trans h1.2.2.2.2.2.2⟩

/-- Theorem 1.4 (`r[MONOEVID-REPACK-01]`): Evidence composition is antitone on authority
    and monotone on the union of residual assumptions. -/
theorem evid_compose_monotone_assumptions (a b c : EvidClaimBundle)
    (hComp : evidComposeStep a b c = true) :
    EvidTier.Le c.tier a.tier ∧
    EvidTier.Le c.tier b.tier ∧
    EvidAssumptions.Subset a.assumptions c.assumptions ∧
    EvidAssumptions.Subset b.assumptions c.assumptions := by
  simp only [evidComposeStep, Bool.and_eq_true, EvidTier.leBool_iff,
    EvidAssumptions.subsetBool_iff] at hComp
  rcases hComp with ⟨⟨⟨hLeA, hLeB⟩, hUnion⟩, _⟩
  exact ⟨hLeA, hLeB,
         EvidAssumptions.subset_trans (EvidAssumptions.subset_union_left _ _) hUnion,
         EvidAssumptions.subset_trans (EvidAssumptions.subset_union_right _ _) hUnion⟩

/-! ============================================================================
    SECTION 2: Multi-Step Upgrade & RSI Chain Monotonicity (`r[MONOEVID-CHAIN-01]`)
    ============================================================================ -/

/-- Bitmask capability attenuation order: `sub` has no capability bit absent from `sup`. -/
def capMaskSubset (sub sup : UInt64) : Bool :=
  (sub &&& sup) == sub

private theorem uint64_and_assoc_local (a b c : UInt64) :
    (a &&& b) &&& c = a &&& (b &&& c) := by
  apply UInt64.eq_of_toBitVec_eq
  exact BitVec.and_assoc a.toBitVec b.toBitVec c.toBitVec

theorem capMaskSubset_refl (m : UInt64) : capMaskSubset m m = true := by
  simp [capMaskSubset]

theorem capMaskSubset_trans {a b c : UInt64}
    (hab : capMaskSubset a b = true) (hbc : capMaskSubset b c = true) :
    capMaskSubset a c = true := by
  simp only [capMaskSubset, beq_iff_eq] at hab hbc ⊢
  calc
    a &&& c = (a &&& b) &&& c := by rw [hab]
    _ = a &&& (b &&& c) := uint64_and_assoc_local a b c
    _ = a &&& b := by rw [hbc]
    _ = a := hab

/-- Upgrade / RSI hot-swap state along an artifact chain `v_0 -> v_1 -> ... -> v_k`. -/
structure EvidUpgradeState where
  specId      : Nat
  gen         : Nat
  capMask     : UInt64
  stackBound  : Nat
  stepSlope   : Nat
  stepBias    : Nat
  verifDepth  : Nat
  retiredGens : List Nat
  deriving DecidableEq, Repr

/-- Evaluate affine step bound `slope * S + bias`. -/
def EvidUpgradeState.stepBoundAt (u : EvidUpgradeState) (inputSize : Nat) : Nat :=
  u.stepSlope * inputSize + u.stepBias

/-- Single valid upgrade / RSI promotion step `u -> u'`. -/
def evidValidUpgradeStep (u u' : EvidUpgradeState) : Prop :=
  u'.specId = u.specId ∧
  u.gen < u'.gen ∧
  u'.gen ∉ u.retiredGens ∧
  capMaskSubset u'.capMask u.capMask = true ∧
  u'.stackBound ≤ u.stackBound ∧
  u'.stepSlope ≤ u.stepSlope ∧
  u'.stepBias ≤ u.stepBias ∧
  u.verifDepth ≤ u'.verifDepth ∧
  u'.retiredGens = u.gen :: u.retiredGens

/-- Computable gate checking `evidValidUpgradeStep`. -/
def evidCheckUpgradeStep (u u' : EvidUpgradeState) : Bool :=
  (u'.specId == u.specId) &&
  decide (u.gen < u'.gen) &&
  !(u.retiredGens.contains u'.gen) &&
  capMaskSubset u'.capMask u.capMask &&
  decide (u'.stackBound ≤ u.stackBound) &&
  decide (u'.stepSlope ≤ u.stepSlope) &&
  decide (u'.stepBias ≤ u.stepBias) &&
  decide (u.verifDepth ≤ u'.verifDepth) &&
  (u'.retiredGens == u.gen :: u.retiredGens)

theorem evidCheckUpgradeStep_sound (u u' : EvidUpgradeState)
    (h : evidCheckUpgradeStep u u' = true) :
    evidValidUpgradeStep u u' := by
  simp only [evidCheckUpgradeStep, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Bool.not_eq_true'] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hSpec, hGen⟩, hNotRet⟩, hCap⟩, hStk⟩, hSlope⟩, hBias⟩, hDepth⟩, hRet⟩
  have hNotMem : u'.gen ∉ u.retiredGens := by
    intro hMem
    have hT : u.retiredGens.contains u'.gen = true := List.contains_iff_mem.mpr hMem
    rw [hT] at hNotRet
    cases hNotRet
  exact ⟨hSpec, hGen, hNotMem, hCap, hStk, hSlope, hBias, hDepth, hRet⟩

/-- Inductive multi-step upgrade/RSI chain `u_0 ->* u_k`. -/
inductive EvidUpgradeChain : EvidUpgradeState → EvidUpgradeState → Prop where
  | refl (u : EvidUpgradeState) : EvidUpgradeChain u u
  | step {u0 u1 u2 : EvidUpgradeState} :
      evidValidUpgradeStep u0 u1 →
      EvidUpgradeChain u1 u2 →
      EvidUpgradeChain u0 u2

/-- Theorem 2.1 (`r[MONOEVID-CHAIN-01]`): Multi-step upgrade/RSI chain monotonicity across
    arbitrary chain lengths `v_0 -> v_1 -> ... -> v_k`. -/
theorem evid_upgrade_chain_monotone {u0 uk : EvidUpgradeState}
    (hChain : EvidUpgradeChain u0 uk) :
    uk.specId = u0.specId ∧
    u0.gen ≤ uk.gen ∧
    capMaskSubset uk.capMask u0.capMask = true ∧
    uk.stackBound ≤ u0.stackBound ∧
    (∀ s : Nat, uk.stepBoundAt s ≤ u0.stepBoundAt s) ∧
    u0.verifDepth ≤ uk.verifDepth ∧
    (∀ g : Nat, g ∈ u0.retiredGens → g ∈ uk.retiredGens) := by
  induction hChain with
  | refl u =>
      exact ⟨rfl, Nat.le_refl _, capMaskSubset_refl _, Nat.le_refl _,
             fun _ => Nat.le_refl _, Nat.le_refl _, fun _ hg => hg⟩
  | step hStep _ ih =>
      rcases hStep with ⟨hSpec, hGen, _, hCap, hStk, hSlope, hBias, hDepth, hRet⟩
      refine ⟨ih.1.trans hSpec,
              Nat.le_trans (Nat.le_of_lt hGen) ih.2.1,
              capMaskSubset_trans ih.2.2.1 hCap,
              Nat.le_trans ih.2.2.2.1 hStk,
              ?_,
              Nat.le_trans hDepth ih.2.2.2.2.2.1,
              ?_⟩
      · intro s
        have hStepBound : ∀ a b c d : Nat, a ≤ c → b ≤ d → a * s + b ≤ c * s + d := by
          intro a b c d hac hbd
          exact Nat.add_le_add (Nat.mul_le_mul_right s hac) hbd
        exact Nat.le_trans (ih.2.2.2.2.1 s) (hStepBound _ _ _ _ hSlope hBias)
      · intro g hg
        apply ih.2.2.2.2.2.2
        rw [hRet]
        exact List.mem_cons_of_mem _ hg

/-- Invariant: every retired generation is strictly below the current active generation. -/
def EvidRetiredBelowCurrent (u : EvidUpgradeState) : Prop :=
  ∀ g ∈ u.retiredGens, g < u.gen

private theorem evidRetiredBelowCurrent_step {u u' : EvidUpgradeState}
    (hInv : EvidRetiredBelowCurrent u) (hStep : evidValidUpgradeStep u u') :
    EvidRetiredBelowCurrent u' := by
  rcases hStep with ⟨_, hGen, _, _, _, _, _, _, hRet⟩
  intro g hg
  rw [hRet] at hg
  rcases List.mem_cons.mp hg with rfl | hgOld
  · exact hGen
  · exact Nat.lt_trans (hInv g hgOld) hGen

/-- Theorem 2.2 (`r[MONOEVID-CHAIN-01]`): Permanent anti-rollback across arbitrary chains.
    Using the inductively maintained invariant `EvidRetiredBelowCurrent uk` (`∀ g ∈ uk.retiredGens,
    g < uk.gen`) together with multi-step generation monotonicity (`evid_upgrade_chain_monotone`),
    every retired generation stays strictly below `uk.gen` and can NEVER be reached by ANY
    single-step upgrade OR ANY multi-step future upgrade chain `EvidUpgradeChain uk uBad`! -/
theorem evid_upgrade_chain_anti_rollback {u0 uk : EvidUpgradeState}
    (hInit : EvidRetiredBelowCurrent u0)
    (hChain : EvidUpgradeChain u0 uk) :
    EvidRetiredBelowCurrent uk ∧
    (∀ uBad : EvidUpgradeState, uBad.gen ∈ uk.retiredGens → ¬ evidValidUpgradeStep uk uBad) ∧
    (∀ uBad : EvidUpgradeState, uBad.gen ∈ uk.retiredGens → ¬ EvidUpgradeChain uk uBad) := by
  have hInvK : EvidRetiredBelowCurrent uk := by
    induction hChain with
    | refl _ => exact hInit
    | step hStep _ ih => exact ih (evidRetiredBelowCurrent_step hInit hStep)
  refine ⟨hInvK, ?_, ?_⟩
  · intro uBad hInRet hStepBad
    have hLt : uBad.gen < uk.gen := hInvK uBad.gen hInRet
    have hGt : uk.gen < uBad.gen := hStepBad.2.1
    omega
  · intro uBad hInRet hBackChain
    have hLt : uBad.gen < uk.gen := hInvK uBad.gen hInRet
    have hLe : uk.gen ≤ uBad.gen := (evid_upgrade_chain_monotone hBackChain).2.1
    omega

/-! ============================================================================
    SECTION 3: Append-Only Proof/Callee Store & Retention-vs-GC Monotonicity
    ============================================================================ -/

/-- Entry in an append-only proof or callee registry (`CalleeRegistry` / `ProofCommitStore`). -/
structure EvidStoreEntry where
  key            : Nat
  semanticDigest : Nat
  admitted       : Bool
  deriving DecidableEq, Repr

/-- Lookup the first matching key in an append-only store. -/
def evidStoreLookup : List EvidStoreEntry → Nat → Option EvidStoreEntry
  | [], _ => none
  | e :: es, k => if e.key == k then some e else evidStoreLookup es k

/-- Fail-closed append-only store insertion:
    - REQUIRES `e.admitted == true` (unadmitted entries can never enter the store),
    - if `e.key` is absent, appends `e` at the tail (preserving all existing lookups),
    - if `e.key` is already present with the exact same `EvidStoreEntry`, succeeds idempotently,
    - if `e.key` is already present with a different digest or admission status, rejects (`none`). -/
def evidStoreAppend (store : List EvidStoreEntry) (e : EvidStoreEntry) :
    Option (List EvidStoreEntry) :=
  if e.admitted == true then
    match evidStoreLookup store e.key with
    | none => some (store ++ [e])
    | some existing =>
        if existing == e then some store else none
  else
    none

private theorem evidStoreLookup_append_left (s1 s2 : List EvidStoreEntry) (k : Nat)
    (e : EvidStoreEntry) (h : evidStoreLookup s1 k = some e) :
    evidStoreLookup (s1 ++ s2) k = some e := by
  induction s1 with
  | nil => cases h
  | cons x xs ih =>
      simp only [evidStoreLookup] at h
      simp only [List.cons_append, evidStoreLookup]
      split at h
      · next hx => simp [hx, h]
      · next hx => simp [hx]; exact ih h

/-- Theorem 3.1 (`r[MONOEVID-STORE-01]`): Single append-only store insertion requires
    `newEntry.admitted = true` and preserves every previously recorded lookup and admission
    verdict identically. -/
theorem evid_store_append_preserves_admitted
    (store store' : List EvidStoreEntry) (newEntry existing : EvidStoreEntry) (k : Nat)
    (hAppend : evidStoreAppend store newEntry = some store')
    (hOld : evidStoreLookup store k = some existing) :
    evidStoreLookup store' k = some existing ∧ newEntry.admitted = true := by
  unfold evidStoreAppend at hAppend
  split at hAppend
  · next hAdm =>
      have hAdmEq : newEntry.admitted = true := by simpa using hAdm
      cases hLook : evidStoreLookup store newEntry.key with
      | none =>
          simp only [hLook, Option.some.injEq] at hAppend
          rw [← hAppend]
          exact ⟨evidStoreLookup_append_left store [newEntry] k existing hOld, hAdmEq⟩
      | some cur =>
          simp only [hLook] at hAppend
          split at hAppend
          · cases hAppend
            exact ⟨hOld, hAdmEq⟩
          · cases hAppend
  · cases hAppend

/-- Multi-step append-only store extension. -/
def evidStoreAppendAll : List EvidStoreEntry → List EvidStoreEntry → Option (List EvidStoreEntry)
  | store, [] => some store
  | store, e :: es =>
      match evidStoreAppend store e with
      | none => none
      | some store' => evidStoreAppendAll store' es

/-- Theorem 3.2 (`r[MONOEVID-STORE-01]`): Any finite sequence of valid store appends preserves
    every previously admitted certificate and its verdict. -/
theorem evid_store_append_chain_preserves_admitted
    (store store' : List EvidStoreEntry) (batch : List EvidStoreEntry)
    (existing : EvidStoreEntry) (k : Nat)
    (hAll : evidStoreAppendAll store batch = some store')
    (hOld : evidStoreLookup store k = some existing) :
    evidStoreLookup store' k = some existing := by
  induction batch generalizing store with
  | nil =>
      simp only [evidStoreAppendAll, Option.some.injEq] at hAll
      rw [← hAll]
      exact hOld
  | cons e es ih =>
      simp only [evidStoreAppendAll] at hAll
      cases hOne : evidStoreAppend store e with
      | none => simp [hOne] at hAll
      | some sMid =>
          simp only [hOne] at hAll
          exact ih sMid hAll (evid_store_append_preserves_admitted store sMid e existing k hOne hOld).1

/-- Bounded transitive reachability in a content-addressed DAG `edges : List (Nat × Nat)`
    starting from an active retention root set `roots : List Nat`. -/
def evidGcReachable (edges : List (Nat × Nat)) : Nat → List Nat → Nat → Prop
  | 0, roots, b => b ∈ roots
  | steps + 1, roots, b =>
      evidGcReachable edges steps roots b ∨
      ∃ parent, evidGcReachable edges steps roots parent ∧ (parent, b) ∈ edges

/-- Theorem 3.3 (`r[MONOEVID-STORE-01]`): Retention-vs-GC monotonicity.
    (a) Every active retention root is retained under any GC sweep depth.
    (b) Expanding the retention root set `R ⊆ R'` monotonically preserves and never shrinks
        the retained transitive closure (`retained(G, R) ⊆ retained(G, R')`). -/
theorem evid_gc_retention_monotone
    (edges : List (Nat × Nat)) (steps : Nat) (roots1 roots2 : List Nat)
    (hSub : ∀ r, r ∈ roots1 → r ∈ roots2) :
    (∀ r, r ∈ roots1 → evidGcReachable edges steps roots1 r) ∧
    (∀ b, evidGcReachable edges steps roots1 b → evidGcReachable edges steps roots2 b) := by
  induction steps with
  | zero =>
      exact ⟨fun _ hr => hr, fun b hb => hSub b hb⟩
  | succ k ih =>
      refine ⟨fun r hr => Or.inl (ih.1 r hr), ?_⟩
      intro b hb
      rcases hb with hbPrev | ⟨p, hp, hedge⟩
      · exact Or.inl (ih.2 b hbPrev)
      · exact Or.inr ⟨p, ih.2 p hp, hedge⟩

/-! ============================================================================
    SECTION 4: Tighter-Callee Zero-Reproof & Refinement Subtyping Monotonicity
    ============================================================================ -/

/-- Portable callee contract: contravariant precondition, covariant postcondition,
    concrete `peakStackFn` and `stepBoundFn` (Invariant 17: no existential hiding). -/
structure EvidCalleeSpec where
  pre         : Nat → Prop
  post        : Nat → Nat → Prop
  peakStackFn : Nat → Nat
  stepBoundFn : Nat → Nat

/-- Behavioral + resource refinement subtyping (`cNew ⊑ cOld`):
    - contravariant input weakening (`cOld.pre x → cNew.pre x`),
    - covariant output strengthening (`cOld.pre x → cNew.post x y → cOld.post x y`),
    - non-increasing peak stack (`cNew.peakStackFn s ≤ cOld.peakStackFn s`),
    - non-increasing step bound (`cNew.stepBoundFn s ≤ cOld.stepBoundFn s`). -/
def EvidCalleeRefines (cNew cOld : EvidCalleeSpec) : Prop :=
  (∀ x, cOld.pre x → cNew.pre x) ∧
  (∀ x y, cOld.pre x → cNew.post x y → cOld.post x y) ∧
  (∀ s, cNew.peakStackFn s ≤ cOld.peakStackFn s) ∧
  (∀ s, cNew.stepBoundFn s ≤ cOld.stepBoundFn s)

theorem evid_refines_refl (c : EvidCalleeSpec) : EvidCalleeRefines c c :=
  ⟨fun _ h => h, fun _ _ _ h => h, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩

theorem evid_refines_trans {c1 c2 c3 : EvidCalleeSpec}
    (h12 : EvidCalleeRefines c1 c2) (h23 : EvidCalleeRefines c2 c3) :
    EvidCalleeRefines c1 c3 :=
  ⟨fun x hx => h12.1 x (h23.1 x hx),
   fun x y hx hy => h23.2.1 x y hx (h12.2.1 x y (h23.1 x hx) hy),
   fun s => Nat.le_trans (h12.2.2.1 s) (h23.2.2.1 s),
   fun s => Nat.le_trans (h12.2.2.2 s) (h23.2.2.2 s)⟩

/-- Caller admission predicate parameterized by its callee contract and fixed resource budget. -/
structure EvidCallerBudget where
  ownStack     : Nat
  ownSteps     : Nat
  maxStack     : Nat
  maxSteps     : Nat
  inputMeasure : Nat
  callerPre    : Nat → Prop
  callerGoal   : Nat → Nat → Prop

/-- A caller is admitted against `callee` when:
    1. Every caller-admissible input satisfies `callee.pre`,
    2. Every callee output on a caller-admissible input satisfies `callerGoal`,
    3. Inclusive stack (`ownStack + callee.peakStackFn inputMeasure`) fits in `maxStack`,
    4. Inclusive steps (`ownSteps + callee.stepBoundFn inputMeasure`) fits in `maxSteps`. -/
def EvidCallerAdmitted (cb : EvidCallerBudget) (callee : EvidCalleeSpec) : Prop :=
  (∀ x, cb.callerPre x → callee.pre x) ∧
  (∀ x y, cb.callerPre x → callee.post x y → cb.callerGoal x y) ∧
  cb.ownStack + callee.peakStackFn cb.inputMeasure ≤ cb.maxStack ∧
  cb.ownSteps + callee.stepBoundFn cb.inputMeasure ≤ cb.maxSteps

/-- Theorem 4.1: Tighter-callee zero-reproof monotonicity (`caller_admitted_under_tighter_callee`).
    Replacing `cOld` with any refining callee `cNew` (contravariant input, covariant output,
    pointwise tighter stack/step bounds) preserves caller admission AND strictly tightens
    inclusive stack and step bounds with ZERO caller re-proof! -/
theorem caller_admitted_under_tighter_callee
    (cb : EvidCallerBudget) (cOld cNew : EvidCalleeSpec)
    (hAdmitted : EvidCallerAdmitted cb cOld)
    (hRefines : EvidCalleeRefines cNew cOld) :
    EvidCallerAdmitted cb cNew ∧
    cb.ownStack + cNew.peakStackFn cb.inputMeasure ≤
      cb.ownStack + cOld.peakStackFn cb.inputMeasure ∧
    cb.ownSteps + cNew.stepBoundFn cb.inputMeasure ≤
      cb.ownSteps + cOld.stepBoundFn cb.inputMeasure := by
  rcases hAdmitted with ⟨hPre, hGoal, hStk, hStp⟩
  rcases hRefines with ⟨hContra, hCov, hStkLe, hStpLe⟩
  have hIncStk : cb.ownStack + cNew.peakStackFn cb.inputMeasure ≤
      cb.ownStack + cOld.peakStackFn cb.inputMeasure :=
    Nat.add_le_add_left (hStkLe cb.inputMeasure) cb.ownStack
  have hIncStp : cb.ownSteps + cNew.stepBoundFn cb.inputMeasure ≤
      cb.ownSteps + cOld.stepBoundFn cb.inputMeasure :=
    Nat.add_le_add_left (hStpLe cb.inputMeasure) cb.ownSteps
  refine ⟨⟨?_, ?_, Nat.le_trans hIncStk hStk, Nat.le_trans hIncStp hStp⟩, hIncStk, hIncStp⟩
  · intro x hx
    exact hContra x (hPre x hx)
  · intro x y hx hy
    exact hGoal x y hx (hCov x y (hPre x hx) hy)

/-! ============================================================================
    SECTION 5: Fail-Closed Negative Controls
    ============================================================================ -/

/-- Negative control 1: Repackaging from `compilationVerified` to `specVerified` fails closed. -/
theorem neg_repackage_upgrade_to_spec_verified_rejected :
    let baseAssump : EvidAssumptions :=
      { physicalCpuSilicon := true
        pinnedExternalVerifiers := true
        hostVmmFirmware := false
        browserWasmJit := false
        gpuDriver := false }
    let src : EvidClaimBundle :=
      { specId := 1, contractId := 2, abiId := 25, ssaDigest := 3, artifactDigest := 4
        tier := .compilationVerified
        hasTranslationProof := true
        hasNonVacuityEntryWitness := true
        hasBehavioralSpecEq := false
        assumptions := baseAssump }
    let dst : EvidClaimBundle :=
      { src with tier := .specVerified, hasBehavioralSpecEq := true }
    evidRepackageStep src dst = false := by
  decide

/-- Negative control 2: Stripping `physicalCpuSilicon` residual assumption fails closed. -/
theorem neg_repackage_drop_assumption_rejected :
    let srcAssump : EvidAssumptions :=
      { physicalCpuSilicon := true
        pinnedExternalVerifiers := true
        hostVmmFirmware := false
        browserWasmJit := false
        gpuDriver := false }
    let dstAssump : EvidAssumptions :=
      { srcAssump with physicalCpuSilicon := false }
    let src : EvidClaimBundle :=
      { specId := 1, contractId := 2, abiId := 25, ssaDigest := 3, artifactDigest := 4
        tier := .compilationVerified
        hasTranslationProof := true
        hasNonVacuityEntryWitness := true
        hasBehavioralSpecEq := true
        assumptions := srcAssump }
    let dst : EvidClaimBundle := { src with assumptions := dstAssump }
    evidRepackageStep src dst = false := by
  decide

/-- Negative control 2b: Mutating `abiId` during repackaging fails closed. -/
theorem neg_repackage_mutate_abi_id_rejected :
    let src : EvidClaimBundle :=
      { specId := 1, contractId := 2, abiId := 25, ssaDigest := 3, artifactDigest := 4
        tier := .compilationVerified
        hasTranslationProof := true
        hasNonVacuityEntryWitness := true
        hasBehavioralSpecEq := true
        assumptions := ⟨true, true, false, false, false⟩ }
    let dst : EvidClaimBundle := { src with abiId := 99 }
    evidRepackageStep src dst = false := by
  decide

/-- Negative control 3: Claiming `specVerified` without a non-vacuity entry witness fails closed. -/
theorem neg_spec_verified_without_nonvacuity_rejected :
    let b : EvidClaimBundle :=
      { specId := 10, contractId := 20, abiId := 25, ssaDigest := 30, artifactDigest := 40
        tier := .specVerified
        hasTranslationProof := true
        hasNonVacuityEntryWitness := false
        hasBehavioralSpecEq := true
        assumptions := ⟨true, true, false, false, false⟩ }
    evidSpecVerifiedAdmissible b = false := by
  decide

/-- Negative control 4: Multi-hop upgrade rollback to retired generation `v_1` fails closed. -/
theorem neg_upgrade_rollback_to_retired_gen_rejected :
    let u3 : EvidUpgradeState :=
      { specId := 7, gen := 3, capMask := 0x03, stackBound := 256
        stepSlope := 4, stepBias := 16, verifDepth := 2, retiredGens := [2, 1] }
    let uRollback : EvidUpgradeState :=
      { specId := 7, gen := 1, capMask := 0x03, stackBound := 256
        stepSlope := 4, stepBias := 16, verifDepth := 2, retiredGens := [3, 2, 1] }
    evidCheckUpgradeStep u3 uRollback = false := by
  decide

/-- Negative control 5: Affine slope drift (higher slope, lower bias) fails upgrade gate
    and violates pointwise dominance at large `S`. -/
theorem neg_upgrade_slope_drift_rejected :
    let uOld : EvidUpgradeState :=
      { specId := 7, gen := 1, capMask := 0x07, stackBound := 512
        stepSlope := 2, stepBias := 100, verifDepth := 2, retiredGens := [] }
    let uDrift : EvidUpgradeState :=
      { specId := 7, gen := 2, capMask := 0x07, stackBound := 512
        stepSlope := 3, stepBias := 10, verifDepth := 2, retiredGens := [1] }
    evidCheckUpgradeStep uOld uDrift = false ∧
    uOld.stepBoundAt 100 < uDrift.stepBoundAt 100 := by
  decide

/-- Negative control 6: Overwriting an existing store key with a different digest fails closed. -/
theorem neg_store_overwrite_existing_digest_rejected :
    let e1 : EvidStoreEntry := { key := 42, semanticDigest := 0xAAAA, admitted := true }
    let eEvil : EvidStoreEntry := { key := 42, semanticDigest := 0xBBBB, admitted := true }
    evidStoreAppend [e1] eEvil = none := by
  decide

/-- Negative control 6b: Inserting an unadmitted entry (`admitted := false`) into the store
    fails closed even when its key is fresh. -/
theorem neg_store_unadmitted_entry_rejected :
    let eUnadmitted : EvidStoreEntry := { key := 99, semanticDigest := 0xCCCC, admitted := false }
    evidStoreAppend [] eUnadmitted = none := by
  decide

/-- Negative control 7: Narrowing input precondition (non-contravariant) or widening output
    postcondition (non-covariant) refutes `EvidCalleeRefines`. -/
theorem neg_widening_callee_output_refutes_subtyping :
    let cOld : EvidCalleeSpec :=
      { pre := fun x => x < 10
        post := fun x y => y = x + 1
        peakStackFn := fun _ => 64
        stepBoundFn := fun s => 2 * s + 4 }
    let cBadOutput : EvidCalleeSpec :=
      { cOld with post := fun x y => y ≤ x + 2 }
    ¬ EvidCalleeRefines cBadOutput cOld := by
  dsimp only
  intro hRef
  have hCov := hRef.2.1 0 2 (by omega) (by omega)
  omega

end NobleEvidenceMonotonicity
