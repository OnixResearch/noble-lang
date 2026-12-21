/-
  NobleTwoLevelSpecSem.lean — Idea #3: Two-Level Equality Discipline
  (Strict Level-0 ABI/Bytes Equality vs. Observational Level-1 Spec Equality).

  Pure standard Lean 4.35 module:
  - ZERO HoTT / Cubical / 2LTT axioms
  - `#print axioms` on EVERY exported theorem ⊆ ["propext", "Classical.choice", "Quot.sound"]
  - ZERO `sorry`, ZERO `admit`, ZERO `bv_decide`, ZERO `native_decide`, ZERO `partial`

  Provides:
  1. `VerificationTier` (`T1_NATIVE_BYTES`, `T1_RTL_HARDWARE`, `T2_PORTABLE_BYTECODE`,
     `T3_ACCEL_IR`) and `StrictArtifact` (tier, code bytes, ABI stack budget, clobber mask).
  2. Level-0 `StrictByteEq` (strict intensional ABI/byte identity) with equivalence laws
     and `strictByteEq_iff_eq`.
  3. Level-1 `SpecObsEq` (observational functional equivalence) with equivalence laws
     `specObsEq_refl`, `specObsEq_symm`, `specObsEq_trans`, and `SpecLevel1Invariant`.
  4. `strict_embeds_into_obs`: Level-0 strict equality embeds into Level-1 observational equality.
  5. `obs_does_not_collapse_strict`: concrete witness of distinct `T1_NATIVE_BYTES` x86-64
     vs. `T2_PORTABLE_BYTECODE` WASM artifacts with different byte lengths and stack budgets
     satisfying `SpecObsEq` while `¬ StrictByteEq`.
  6. `twoLevel_nonleakage_under_optPath_and_repEquiv`: replacing an artifact along any
     `OptPath` and conjugating internal state by any `RepEquiv` preserves Level-1 `SpecObsEq`
     and every `SpecLevel1Invariant` predicate regardless of Level-0 byte/ABI/tier changes.
  7. Fail-closed negative controls (`neg_level0_byteLen_predicate_leaks`,
     `neg_level0_tier_predicate_leaks`, `neg_level0_stack_predicate_leaks`) formally
     justifying `E_TWO_LEVEL_SPEC_LEAK`.
-/

import NobleOptPathGroupoidSem

namespace NobleTwoLevelSpecSem

open NobleBaseDefs
open NobleUnivalentTransportSem
open NobleOptPathGroupoidSem

/-! ============================================================================
    SECTION 1: Verification Tiers & Strict Level-0 Artifacts
    ============================================================================ -/

/-- Honest verification tier declared by every Noble `impl_cert`. -/
inductive VerificationTier where
  | T1_NATIVE_BYTES
  | T1_RTL_HARDWARE
  | T2_PORTABLE_BYTECODE
  | T3_ACCEL_IR
  deriving DecidableEq, Repr

/-- Level-0 strict target artifact carrying exact bytes, tier, ABI stack bound,
    and register clobber mask. -/
structure StrictArtifact where
  tier          : VerificationTier
  codeBytes     : List UInt8
  abiStackBytes : Nat
  clobberMask   : BitVec 64
  deriving DecidableEq, Repr

/-! ============================================================================
    SECTION 2: Level-0 Strict Equality vs. Level-1 Observational Equality
    ============================================================================ -/

/-- Level-0 strict intensional equality: identical verification tier, exact code bytes,
    exact ABI stack budget, and exact clobber mask. -/
def StrictByteEq (a b : StrictArtifact) : Prop :=
  a.tier = b.tier ∧
  a.codeBytes = b.codeBytes ∧
  a.abiStackBytes = b.abiStackBytes ∧
  a.clobberMask = b.clobberMask

theorem strictByteEq_iff_eq (a b : StrictArtifact) :
    StrictByteEq a b ↔ a = b := by
  cases a
  cases b
  unfold StrictByteEq
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    subst h1; subst h2; subst h3; subst h4
    rfl
  · intro h
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem strictByteEq_refl (a : StrictArtifact) : StrictByteEq a a :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem strictByteEq_symm {a b : StrictArtifact} (h : StrictByteEq a b) : StrictByteEq b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem strictByteEq_trans {a b c : StrictArtifact}
    (hab : StrictByteEq a b) (hbc : StrictByteEq b c) : StrictByteEq a c :=
  ⟨hab.1.trans hbc.1, hab.2.1.trans hbc.2.1, hab.2.2.1.trans hbc.2.2.1, hab.2.2.2.trans hbc.2.2.2⟩

/-- Level-1 observational (frozen `spec_id`) equality: two artifacts agree on every input
    under `eval`, independent of Level-0 encoding, tier, stack budget, or clobbers. -/
def SpecObsEq {In Out : Type} (eval : StrictArtifact → In → Out)
    (a b : StrictArtifact) : Prop :=
  ∀ inp : In, eval a inp = eval b inp

theorem specObsEq_refl {In Out : Type} (eval : StrictArtifact → In → Out)
    (a : StrictArtifact) : SpecObsEq eval a a :=
  fun _ => rfl

theorem specObsEq_symm {In Out : Type} (eval : StrictArtifact → In → Out)
    {a b : StrictArtifact} (h : SpecObsEq eval a b) : SpecObsEq eval b a :=
  fun inp => (h inp).symm

theorem specObsEq_trans {In Out : Type} (eval : StrictArtifact → In → Out)
    {a b c : StrictArtifact} (hab : SpecObsEq eval a b) (hbc : SpecObsEq eval b c) :
    SpecObsEq eval a c :=
  fun inp => (hab inp).trans (hbc inp)

/-- A predicate on artifacts is Level-1 well-formed (non-leaking) iff it is invariant
    under `SpecObsEq` (cannot distinguish observationally equivalent implementations). -/
def SpecLevel1Invariant {In Out : Type} (eval : StrictArtifact → In → Out)
    (P : StrictArtifact → Prop) : Prop :=
  ∀ a b : StrictArtifact, SpecObsEq eval a b → (P a ↔ P b)

/-- Level-0 strict equality embeds cleanly into Level-1 observational equality. -/
theorem strict_embeds_into_obs {In Out : Type} (eval : StrictArtifact → In → Out)
    {a b : StrictArtifact} (h : StrictByteEq a b) : SpecObsEq eval a b := by
  have hEq : a = b := (strictByteEq_iff_eq a b).mp h
  subst hEq
  exact specObsEq_refl eval a

/-! ============================================================================
    SECTION 3: Concrete Cross-Tier Witness (`T1_NATIVE_BYTES` vs. `T2_PORTABLE_BYTECODE`)
    ============================================================================ -/

/-- Concrete `T1_NATIVE_BYTES` x86-64 artifact: `lea rax, [rdi + rsi]; ret` (5 bytes, 0 stack). -/
def witnessX86AddArtifact : StrictArtifact :=
  { tier          := .T1_NATIVE_BYTES
    codeBytes     := [0x48, 0x8d, 0x04, 0x37, 0xc3]
    abiStackBytes := 0
    clobberMask   := 0x0000000000000001#64 }

/-- Concrete `T2_PORTABLE_BYTECODE` WASM artifact:
    `local.get 0; local.get 1; i64.add; end` (6 bytes, 16-byte shadow stack). -/
def witnessWasmAddArtifact : StrictArtifact :=
  { tier          := .T2_PORTABLE_BYTECODE
    codeBytes     := [0x20, 0x00, 0x20, 0x01, 0x7c, 0x0b]
    abiStackBytes := 16
    clobberMask   := 0#64 }

/-- Concrete cross-tier semantic evaluator recognizing both the x86-64 native bytes
    and the WASM bytecode body as 64-bit addition `inp.1 + inp.2`. -/
def evalCrossTierAdd (a : StrictArtifact) (inp : BitVec 64 × BitVec 64) : BitVec 64 :=
  if a.tier == .T1_NATIVE_BYTES && a.codeBytes == [0x48, 0x8d, 0x04, 0x37, 0xc3] then
    inp.1 + inp.2
  else if a.tier == .T2_PORTABLE_BYTECODE && a.codeBytes == [0x20, 0x00, 0x20, 0x01, 0x7c, 0x0b] then
    inp.1 + inp.2
  else
    0#64

theorem witness_x86_wasm_specObsEq :
    SpecObsEq evalCrossTierAdd witnessX86AddArtifact witnessWasmAddArtifact := by
  intro inp
  unfold evalCrossTierAdd witnessX86AddArtifact witnessWasmAddArtifact
  rfl

theorem witness_x86_wasm_not_strictByteEq :
    ¬ StrictByteEq witnessX86AddArtifact witnessWasmAddArtifact := by
  intro h
  have hTier : VerificationTier.T1_NATIVE_BYTES = VerificationTier.T2_PORTABLE_BYTECODE := h.1
  exact VerificationTier.noConfusion hTier

/-- Level-1 observational equality does NOT collapse Level-0 strict equality:
    there exist concrete `T1_NATIVE_BYTES` and `T2_PORTABLE_BYTECODE` artifacts with
    distinct byte lengths and stack budgets that satisfy `SpecObsEq` while `¬ StrictByteEq`. -/
theorem obs_does_not_collapse_strict :
    ∃ (eval : StrictArtifact → (BitVec 64 × BitVec 64) → BitVec 64)
      (a b : StrictArtifact),
      a.tier = .T1_NATIVE_BYTES ∧
      b.tier = .T2_PORTABLE_BYTECODE ∧
      a.codeBytes.length ≠ b.codeBytes.length ∧
      a.abiStackBytes ≠ b.abiStackBytes ∧
      SpecObsEq eval a b ∧
      ¬ StrictByteEq a b :=
  ⟨evalCrossTierAdd, witnessX86AddArtifact, witnessWasmAddArtifact,
   rfl, rfl, by decide, by decide, witness_x86_wasm_specObsEq, witness_x86_wasm_not_strictByteEq⟩

/-! ============================================================================
    SECTION 4: Two-Level Non-Leakage Under `OptPath` & `RepEquiv`
    ============================================================================ -/

/-- Any proof-relevant `OptPath` between two `StrictArtifact`s yields Level-1 `SpecObsEq`,
    regardless of Level-0 changes to bytes, tier, stack budget, or clobber mask. -/
theorem optPath_preserves_specObsEq {State : Type}
    (eval : StrictArtifact → State → State)
    {src dst : StrictArtifact}
    (p : OptPath eval src dst) :
    SpecObsEq eval src dst :=
  fun s => (p.sem_preserved s).symm

/-- Unified Two-Level Non-Leakage Theorem (connecting Ideas #1, #2, and #3):
    Replacing `src` with `mid` along ANY proof-relevant `OptPath eval src mid` AND
    replacing `mid` with `dst` whose internal state is conjugated across ANY
    `RepEquiv α β` (`implB` refining `transportOp e (eval mid)`) preserves:
    1. Level-1 `SpecObsEq eval src mid`
    2. Level-1 `SpecObsEq eval src dst` (frozen `spec_id` behavioral invariant)
    3. Every `SpecLevel1Invariant` specification predicate `P`, completely independent
       of Level-0 strict byte, stack, clobber, or verification-tier changes. -/
theorem twoLevel_nonleakage_under_optPath_and_repEquiv {α β : Type}
    (eval : StrictArtifact → α → α)
    {src mid dst : StrictArtifact}
    (path : OptPath eval src mid)
    (e : RepEquiv α β)
    (implB : β → β)
    (hDst : ∀ a : α, eval dst a = e.invFun (implB (e.toFun a)))
    (hRef : ∀ b : β, implB b = transportOp e (eval mid) b) :
    SpecObsEq eval src mid ∧
    SpecObsEq eval src dst ∧
    (∀ P : StrictArtifact → Prop, SpecLevel1Invariant eval P → (P src ↔ P dst)) := by
  have hSrcMid : SpecObsEq eval src mid := optPath_preserves_specObsEq eval path
  have hMidDst : SpecObsEq eval mid dst := by
    intro a
    rw [hDst a, transport_refinement_sound e (eval mid) implB hRef a]
  have hSrcDst : SpecObsEq eval src dst := specObsEq_trans eval hSrcMid hMidDst
  exact ⟨hSrcMid, hSrcDst, fun P hInv => hInv src dst hSrcDst⟩

/-! ============================================================================
    SECTION 5: Fail-Closed Negative Controls (`E_TWO_LEVEL_SPEC_LEAK`)
    ============================================================================ -/

/-- Fail-closed negative control (`E_TWO_LEVEL_SPEC_LEAK` — byte length):
    A predicate inspecting Level-0 `codeBytes.length` is NOT invariant under Level-1
    `SpecObsEq`, proving that byte-length checks leak Level-0 representation details. -/
theorem neg_level0_byteLen_predicate_leaks :
    ¬ SpecLevel1Invariant evalCrossTierAdd (fun a => a.codeBytes.length = 5) := by
  intro hInv
  have hIff := hInv witnessX86AddArtifact witnessWasmAddArtifact witness_x86_wasm_specObsEq
  have hWasmLen : witnessWasmAddArtifact.codeBytes.length = 5 := hIff.mp (by decide)
  exact absurd hWasmLen (by decide)

/-- Fail-closed negative control (`E_TWO_LEVEL_SPEC_LEAK` — verification tier):
    A predicate inspecting Level-0 `tier` is NOT invariant under Level-1 `SpecObsEq`. -/
theorem neg_level0_tier_predicate_leaks :
    ¬ SpecLevel1Invariant evalCrossTierAdd (fun a => a.tier = .T1_NATIVE_BYTES) := by
  intro hInv
  have hIff := hInv witnessX86AddArtifact witnessWasmAddArtifact witness_x86_wasm_specObsEq
  have hWasmTier : witnessWasmAddArtifact.tier = .T1_NATIVE_BYTES := hIff.mp rfl
  exact VerificationTier.noConfusion hWasmTier

/-- Fail-closed negative control (`E_TWO_LEVEL_SPEC_LEAK` — ABI stack bytes):
    A predicate inspecting Level-0 `abiStackBytes` is NOT invariant under Level-1 `SpecObsEq`. -/
theorem neg_level0_stack_predicate_leaks :
    ¬ SpecLevel1Invariant evalCrossTierAdd (fun a => a.abiStackBytes = 0) := by
  intro hInv
  have hIff := hInv witnessX86AddArtifact witnessWasmAddArtifact witness_x86_wasm_specObsEq
  have hWasmStack : witnessWasmAddArtifact.abiStackBytes = 0 := hIff.mp rfl
  exact absurd hWasmStack (by decide)

end NobleTwoLevelSpecSem
