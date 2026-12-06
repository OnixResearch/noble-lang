/-
  Phase 2C Track D: Crash-Safe AEAD + Durable Nonce Reservation Specification for PDDB.

  Formalizes the production crash-safe PDDB durable nonce-reservation & AEAD seal/open
  state machine (`PddbAeadState`) in pure Lean 4.35 with zero sorryAx, zero native_decide,
  and zero external dependencies:
  - Durable journal fields: `keyEpoch`, `reservedCeiling`, `maxNoncesPerKey`, `committedRecords`.
  - Volatile RAM field: `nextNonce`.
  - Operations: `reserveBatch`, `seal`, `crashReboot`, `rotateKey`, `open`.
  - Exported theorems:
    1. `pddb_init_satisfies_inv`
    2. `pddb_step_preserves_inv` & `pddb_trace_preserves_inv`
    3. `pddb_crash_recovery_never_reuses_nonce`
    4. `pddb_exhaustion_blocks_seal_until_rotate`
    5. `pddb_unreserved_blocks_seal`
    6. `pddb_aead_tamper_fails_closed`
    7. `neg_ram_only_counter_reuses_nonce_on_crash`
-/

namespace NoblePddbAeadSpec

/-- Ideal AEAD authentication tag bound to `(keyEpoch, nonce, bankId, plaintext, aad)`. -/
structure AeadTag where
  keyEpoch : Nat
  nonce : Nat
  bankId : Nat
  plaintext : Nat
  aad : Nat
  deriving DecidableEq, Repr

/-- Deterministic AEAD tag computation. -/
def computeAeadTag (keyEpoch nonce bankId plaintext aad : Nat) : AeadTag :=
  { keyEpoch := keyEpoch
    nonce := nonce
    bankId := bankId
    plaintext := plaintext
    aad := aad }

/-- A sealed PDDB record committed to durable storage. -/
structure SealedRecord where
  keyEpoch : Nat
  nonce : Nat
  bankId : Nat
  plaintext : Nat
  aad : Nat
  tag : AeadTag
  deriving DecidableEq, Repr

/-- Fail-closed error codes for PDDB AEAD operations. -/
inductive PddbErr where
  | E_PDDB_NONCE_EXHAUSTED
  | E_PDDB_NONCE_NOT_RESERVED
  | E_PDDB_AEAD_AUTH_FAILED
  deriving DecidableEq, Repr

/-- Production crash-safe PDDB AEAD state machine.
    `keyEpoch`, `reservedCeiling`, `maxNoncesPerKey`, and `committedRecords` are durable;
    `nextNonce` is volatile RAM. -/
structure PddbAeadState where
  keyEpoch : Nat
  reservedCeiling : Nat
  maxNoncesPerKey : Nat
  committedRecords : List SealedRecord
  nextNonce : Nat
  deriving DecidableEq, Repr

/-- Default 2^32 nonce limit per key epoch (standard AEAD nonce rotation bound). -/
def defaultMaxNoncesPerKey : Nat := 4294967296

/-- Constructive initial PDDB state. -/
def initPddbState (maxNonces : Nat := defaultMaxNoncesPerKey) : PddbAeadState :=
  { keyEpoch := 0
    reservedCeiling := 0
    maxNoncesPerKey := maxNonces
    committedRecords := []
    nextNonce := 0 }

/-- PDDB state machine operations. -/
inductive PddbOp where
  | reserveBatch (delta : Nat)
  | seal (bankId plaintext aad : Nat)
  | crashReboot
  | rotateKey
  | openRec (rec : SealedRecord) (aad : Nat)
  deriving DecidableEq, Repr

/-- Result of a single PDDB operation. -/
inductive PddbStepResult where
  | ok (nextState : PddbAeadState) (emitted : Option SealedRecord)
  | err (code : PddbErr) (unchangedState : PddbAeadState)
  deriving DecidableEq, Repr

/-- Extract the post-operation state from a step result. -/
def PddbStepResult.state : PddbStepResult → PddbAeadState
  | .ok s _ => s
  | .err _ s => s

/-- Execute a single PDDB operation. -/
def pddbStep (s : PddbAeadState) : PddbOp → PddbStepResult
  | .reserveBatch delta =>
      let ceiling' := Nat.min (s.reservedCeiling + delta) s.maxNoncesPerKey
      .ok { s with reservedCeiling := ceiling' } none
  | .seal bankId plaintext aad =>
      if s.nextNonce >= s.maxNoncesPerKey then
        .err .E_PDDB_NONCE_EXHAUSTED s
      else if s.nextNonce >= s.reservedCeiling then
        .err .E_PDDB_NONCE_NOT_RESERVED s
      else
        let tag := computeAeadTag s.keyEpoch s.nextNonce bankId plaintext aad
        let record : SealedRecord :=
          { keyEpoch := s.keyEpoch
            nonce := s.nextNonce
            bankId := bankId
            plaintext := plaintext
            aad := aad
            tag := tag }
        .ok { s with
          nextNonce := s.nextNonce + 1
          committedRecords := record :: s.committedRecords } (some record)
  | .crashReboot =>
      -- Wipe volatile RAM and restore `nextNonce` strictly from durable `reservedCeiling`.
      .ok { s with nextNonce := s.reservedCeiling } none
  | .rotateKey =>
      .ok { s with
        keyEpoch := s.keyEpoch + 1
        reservedCeiling := 0
        nextNonce := 0 } none
  | .openRec rec aad =>
      if rec.tag == computeAeadTag rec.keyEpoch rec.nonce rec.bankId rec.plaintext aad then
        .ok s (some rec)
      else
        .err .E_PDDB_AEAD_AUTH_FAILED s

/-- Execute a finite trace of PDDB operations, threading the state. -/
def pddbRunTrace (s : PddbAeadState) : List PddbOp → PddbAeadState
  | [] => s
  | op :: rest => pddbRunTrace (pddbStep s op).state rest

/-- Global pairwise `(keyEpoch, nonce)` uniqueness across a list of committed records. -/
def PairwiseNonceUnique : List SealedRecord → Prop
  | [] => True
  | r :: rs =>
      (∀ r' ∈ rs, ¬ (r.keyEpoch = r'.keyEpoch ∧ r.nonce = r'.nonce)) ∧
      PairwiseNonceUnique rs

/-- Core crash-safety and nonce-uniqueness invariant for `PddbAeadState`. -/
structure PddbInv (s : PddbAeadState) : Prop where
  nextLeReserved : s.nextNonce ≤ s.reservedCeiling
  reservedLeMax : s.reservedCeiling ≤ s.maxNoncesPerKey
  recordsBounded :
    ∀ r ∈ s.committedRecords,
      r.keyEpoch < s.keyEpoch ∨ (r.keyEpoch = s.keyEpoch ∧ r.nonce < s.nextNonce)
  pairwiseUnique : PairwiseNonceUnique s.committedRecords

-- ============================================================================
-- Helper lemmas (factored cleanly for 8 MiB `nanoda_bin` stack)
-- ============================================================================

private theorem inv_reserveBatch (s : PddbAeadState) (h : PddbInv s) (delta : Nat) :
    PddbInv (pddbStep s (.reserveBatch delta)).state := by
  simp only [pddbStep, PddbStepResult.state]
  refine ⟨?_, ?_, h.recordsBounded, h.pairwiseUnique⟩
  · exact Nat.le_min.mpr ⟨Nat.le_trans h.nextLeReserved (Nat.le_add_right _ _),
      Nat.le_trans h.nextLeReserved h.reservedLeMax⟩
  · exact Nat.min_le_right _ _

private theorem inv_seal (s : PddbAeadState) (h : PddbInv s) (bankId plaintext aad : Nat) :
    PddbInv (pddbStep s (.seal bankId plaintext aad)).state := by
  simp only [pddbStep]
  split
  · exact h
  · split
    · exact h
    · rename_i hNotExh hNotUnres
      simp only [PddbStepResult.state]
      have hLtRes : s.nextNonce < s.reservedCeiling := Nat.lt_of_not_le hNotUnres
      refine ⟨Nat.succ_le_of_lt hLtRes, h.reservedLeMax, ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hrOld
        · exact Or.inr ⟨rfl, Nat.lt_succ_self s.nextNonce⟩
        · rcases h.recordsBounded r hrOld with hLtEp | ⟨hEqEp, hLtN⟩
          · exact Or.inl hLtEp
          · exact Or.inr ⟨hEqEp, Nat.lt_succ_of_lt hLtN⟩
      · constructor
        · intro r' hr' ⟨hEqEp, hEqN⟩
          dsimp only at hEqEp hEqN
          rcases h.recordsBounded r' hr' with hLtEp | ⟨_, hLtN⟩
          · exact Nat.lt_irrefl s.keyEpoch (hEqEp ▸ hLtEp)
          · exact Nat.lt_irrefl s.nextNonce (hEqN ▸ hLtN)
        · exact h.pairwiseUnique

private theorem inv_crashReboot (s : PddbAeadState) (h : PddbInv s) :
    PddbInv (pddbStep s .crashReboot).state := by
  simp only [pddbStep, PddbStepResult.state]
  refine ⟨Nat.le_refl _, h.reservedLeMax, ?_, h.pairwiseUnique⟩
  intro r hr
  rcases h.recordsBounded r hr with hLtEp | ⟨hEqEp, hLtN⟩
  · exact Or.inl hLtEp
  · exact Or.inr ⟨hEqEp, Nat.lt_of_lt_of_le hLtN h.nextLeReserved⟩

private theorem inv_rotateKey (s : PddbAeadState) (h : PddbInv s) :
    PddbInv (pddbStep s .rotateKey).state := by
  simp only [pddbStep, PddbStepResult.state]
  refine ⟨Nat.le_refl 0, Nat.zero_le _, ?_, h.pairwiseUnique⟩
  intro r hr
  rcases h.recordsBounded r hr with hLtEp | ⟨hEqEp, _⟩
  · exact Or.inl (Nat.lt_succ_of_lt hLtEp)
  · exact Or.inl (hEqEp ▸ Nat.lt_succ_self s.keyEpoch)

private theorem inv_openRec (s : PddbAeadState) (h : PddbInv s) (rec : SealedRecord) (aad : Nat) :
    PddbInv (pddbStep s (.openRec rec aad)).state := by
  simp only [pddbStep]
  split <;> exact h

-- ============================================================================
-- Exported Theorems
-- ============================================================================

/-- 1. Constructive witness that `initPddbState` satisfies `PddbInv` (non-vacuous). -/
theorem pddb_init_satisfies_inv (maxNonces : Nat := defaultMaxNoncesPerKey) :
    PddbInv (initPddbState maxNonces) := by
  refine ⟨Nat.le_refl 0, Nat.zero_le maxNonces, ?_, trivial⟩
  intro r hr
  cases hr

/-- 2a. Every single PDDB operation preserves `PddbInv` (including pairwise nonce uniqueness). -/
theorem pddb_step_preserves_inv (s : PddbAeadState) (op : PddbOp) (h : PddbInv s) :
    PddbInv (pddbStep s op).state :=
  match op with
  | .reserveBatch delta => inv_reserveBatch s h delta
  | .seal bankId plaintext aad => inv_seal s h bankId plaintext aad
  | .crashReboot => inv_crashReboot s h
  | .rotateKey => inv_rotateKey s h
  | .openRec rec aad => inv_openRec s h rec aad

/-- 2b. Arbitrary finite traces of PDDB operations preserve `PddbInv` and global
        pairwise `(keyEpoch, nonce)` uniqueness. -/
theorem pddb_trace_preserves_inv (s : PddbAeadState) (ops : List PddbOp) (h : PddbInv s) :
    PddbInv (pddbRunTrace s ops) := by
  induction ops generalizing s with
  | nil => exact h
  | cons op rest ih =>
      exact ih (pddbStep s op).state (pddb_step_preserves_inv s op h)

/-- 3. After ANY `crashReboot`, any subsequent `seal` under the same `keyEpoch`
       produces a nonce strictly greater than EVERY pre-crash sealed nonce under that `keyEpoch`. -/
theorem pddb_crash_recovery_never_reuses_nonce
    (s : PddbAeadState) (hInv : PddbInv s)
    (delta bankId plaintext aad : Nat)
    (sAfterCrash sAfterReserve sAfterSeal : PddbAeadState)
    (rec : SealedRecord)
    (hCrash : pddbStep s .crashReboot = .ok sAfterCrash none)
    (hReserve : pddbStep sAfterCrash (.reserveBatch delta) = .ok sAfterReserve none)
    (hSeal : pddbStep sAfterReserve (.seal bankId plaintext aad) = .ok sAfterSeal (some rec)) :
    ∀ rPre ∈ s.committedRecords, rPre.keyEpoch = s.keyEpoch → rPre.nonce < rec.nonce := by
  simp only [pddbStep] at hCrash
  cases hCrash
  simp only [pddbStep] at hReserve
  cases hReserve
  simp only [pddbStep] at hSeal
  split at hSeal
  · cases hSeal
  · split at hSeal
    · cases hSeal
    · cases hSeal
      intro rPre hrPre hEqEp
      rcases hInv.recordsBounded rPre hrPre with hLtEp | ⟨_, hLtN⟩
      · exact absurd hEqEp (Nat.ne_of_lt hLtEp)
      · exact Nat.lt_of_lt_of_le hLtN hInv.nextLeReserved

/-- 4. When `s.nextNonce >= s.maxNoncesPerKey`, `seal` fails closed with
       `E_PDDB_NONCE_EXHAUSTED` and zero state mutation until `rotateKey` advances `keyEpoch`. -/
theorem pddb_exhaustion_blocks_seal_until_rotate
    (s : PddbAeadState) (bankId plaintext aad : Nat)
    (hExh : s.nextNonce >= s.maxNoncesPerKey) :
    pddbStep s (.seal bankId plaintext aad) = .err .E_PDDB_NONCE_EXHAUSTED s ∧
    (pddbStep s .rotateKey).state.keyEpoch = s.keyEpoch + 1 ∧
    (pddbStep s .rotateKey).state.nextNonce = 0 ∧
    (pddbStep s .rotateKey).state.reservedCeiling = 0 := by
  simp only [pddbStep, PddbStepResult.state, hExh, ↓reduceIte, and_self]

/-- 5. When `s.nextNonce < s.maxNoncesPerKey` and `s.nextNonce >= s.reservedCeiling`,
       `seal` fails closed with `E_PDDB_NONCE_NOT_RESERVED` and zero state mutation. -/
theorem pddb_unreserved_blocks_seal
    (s : PddbAeadState) (bankId plaintext aad : Nat)
    (hNotExh : ¬ (s.nextNonce >= s.maxNoncesPerKey))
    (hUnres : s.nextNonce >= s.reservedCeiling) :
    pddbStep s (.seal bankId plaintext aad) = .err .E_PDDB_NONCE_NOT_RESERVED s := by
  simp only [pddbStep, hNotExh, hUnres, ↓reduceIte]

/-- 6a. Modifying the AEAD tag causes `openRec` to fail closed with `E_PDDB_AEAD_AUTH_FAILED`
        and zero state mutation. -/
theorem pddb_aead_tamper_fails_closed
    (s : PddbAeadState) (rec : SealedRecord) (aad : Nat)
    (hTamper : rec.tag ≠ computeAeadTag rec.keyEpoch rec.nonce rec.bankId rec.plaintext aad) :
    pddbStep s (.openRec rec aad) = .err .E_PDDB_AEAD_AUTH_FAILED s := by
  simp only [pddbStep]
  have hBeq : (rec.tag == computeAeadTag rec.keyEpoch rec.nonce rec.bankId rec.plaintext aad) = false :=
    beq_false_of_ne hTamper
  simp only [hBeq, Bool.false_eq_true, ↓reduceIte]

/-- 6b. Modifying the AAD on a validly-tagged record causes `openRec` to fail closed with
        `E_PDDB_AEAD_AUTH_FAILED` and zero state mutation. -/
theorem pddb_aead_aad_tamper_fails_closed
    (s : PddbAeadState) (rec : SealedRecord) (aad' : Nat)
    (hValidTag : rec.tag = computeAeadTag rec.keyEpoch rec.nonce rec.bankId rec.plaintext rec.aad)
    (hAadDiff : aad' ≠ rec.aad) :
    pddbStep s (.openRec rec aad') = .err .E_PDDB_AEAD_AUTH_FAILED s := by
  apply pddb_aead_tamper_fails_closed
  intro hEq
  rw [hValidTag] at hEq
  simp only [computeAeadTag, AeadTag.mk.injEq] at hEq
  exact hAadDiff hEq.2.2.2.2.symm

-- ============================================================================
-- 7. Negative Control: RAM-only counter collides on crash/reboot
-- ============================================================================

/-- Naive RAM-only nonce counter state (lacks durable reservation). -/
structure NaiveRamCounterState where
  keyEpoch : Nat
  ramNonce : Nat
  committedRecords : List SealedRecord
  deriving DecidableEq, Repr

/-- Naive seal increments volatile `ramNonce` without durable reservation. -/
def naiveSeal (s : NaiveRamCounterState) (bankId plaintext aad : Nat) :
    NaiveRamCounterState × SealedRecord :=
  let record : SealedRecord :=
    { keyEpoch := s.keyEpoch
      nonce := s.ramNonce
      bankId := bankId
      plaintext := plaintext
      aad := aad
      tag := computeAeadTag s.keyEpoch s.ramNonce bankId plaintext aad }
  ({ s with ramNonce := s.ramNonce + 1, committedRecords := record :: s.committedRecords }, record)

/-- Naive crash/reboot resets volatile `ramNonce` back to `1`. -/
def naiveCrashResetToOne (s : NaiveRamCounterState) : NaiveRamCounterState :=
  { s with ramNonce := 1 }

/-- 7. Negative-control theorem: a RAM-only counter reset to `1` on reboot DOES collide
       with an existing `(keyEpoch, 1)` nonce, violating `PairwiseNonceUnique`. -/
theorem neg_ram_only_counter_reuses_nonce_on_crash :
    let s0 : NaiveRamCounterState := { keyEpoch := 0, ramNonce := 1, committedRecords := [] }
    let (s1, r1) := naiveSeal s0 0 111 10
    let sCrash := naiveCrashResetToOne s1
    let (s2, r2) := naiveSeal sCrash 0 222 20
    r1.keyEpoch = r2.keyEpoch ∧ r1.nonce = r2.nonce ∧ ¬ PairwiseNonceUnique s2.committedRecords := by
  refine ⟨rfl, rfl, ?_⟩
  intro hUniq
  exact hUniq.1
    { keyEpoch := 0
      nonce := 1
      bankId := 0
      plaintext := 111
      aad := 10
      tag := computeAeadTag 0 1 0 111 10 }
    (List.mem_cons_self ..) ⟨rfl, rfl⟩

end NoblePddbAeadSpec
