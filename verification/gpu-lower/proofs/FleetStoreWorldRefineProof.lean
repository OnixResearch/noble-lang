import NobleMemSem
import FleetOnixMeshFsmProof
import FleetRisingTideProof
import FleetQuorumAuthProof
import FleetMantleSealProof

/-!
# FleetStoreWorldRefineProof — `NobleMemSem` AST Refinement & Cryptographic Producer Composition

Closes **Audit L1** and **Audit L2** for the Fleet Security TCB proofs in pure Lean 4.35:

1. **`NobleMemSem` `.nssa` Refinement (`onix_mesh_drop_nssa_refines_model`,
   `rising_tide_gate_nssa_refines_model`):**
   - Encodes the exact literal `NobleMemSem.MemProgram` ASTs of
     `kernels/fleet/onix_mesh_drop_fsm.nssa` and `kernels/fleet/rising_tide_promotion_gate.nssa`.
   - Proves universal behavioral refinement (`evalMemProgram prog args mem0`) for ALL 64-bit
     register inputs and ALL arbitrary initial memories `mem0 : Mem`, proving exact return-value
     equality with `FleetOnixMeshFsmProof.dropTransition` and
     `FleetRisingTideProof.evalPromotionGate` PLUS strict memory non-interference (`res.mem = mem0`).
   - Composes directly with `drop_transition_strictly_increasing`,
     `drop_transition_terminal_states_absorbing`, `promotion_gate_admitted_sound`, and
     `promotion_gate_return_code_exhaustive` directly over `NobleMemSem.evalMemProgram`!
2. **Cryptographic Producer Composition (Audit L2):**
   - `quorum_auth_composed_with_verified_sig_producer`: composes `FleetQuorumAuthProof.evalQuorumAuth`
     with ANY external hardware signature verifier `VerifyShardSig : UInt32 → Prop` whose verdict
     populates `slot.sig_verified`, proving that admission (`= 0`) guarantees genuine cryptographic
     verification of shard 0 (Tier 0) and `≥ 2` distinct hardware shards (Tier 2).
   - `mantle_seal_composed_with_crypto_producers`: composes `FleetMantleSealProof.evalMantleSeal`
     with external signature and UKI PCR verifiers, proving default-policy (`flags = 0`) admission
     guarantees verified signature, verified UKI PCR, two distinct builders with identical 256-bit
     NAR digests, and zero Nix binary in the closure.

Pure Lean 4.35 (`0 sorry`, `0 admit`, `0 axiom`, `0 partial`, `0 native_decide`, `0 bv_decide`,
`#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`).
-/

set_option autoImplicit false

namespace FleetStoreWorldRefineProof

open NobleMemSem
open FleetOnixMeshFsmProof
open FleetRisingTideProof
open FleetQuorumAuthProof
open FleetMantleSealProof

private theorem condMem_same (b : Bool) (m : Mem) : condMem b m m = m := by
  funext a; unfold condMem; cases b <;> rfl

/-! ============================================================================
    SECTION 1: `kernels/fleet/onix_mesh_drop_fsm.nssa` → `NobleMemSem.MemProgram`
    ============================================================================ -/

/-- Exact `NobleMemSem.MemProgram` representation of `onix_mesh_drop_transition`
    (`kernels/fleet/onix_mesh_drop_fsm.nssa`, args: `0 = %from_state`, `1 = %to_state`).
    Pure scalar control-flow; zero memory reads or writes. -/
def onixMeshDropMemProg : MemProgram where
  stmts := [
    .bin 10 .eq (.var 0) (.imm 0#64),
    .bin 11 .eq (.var 0) (.imm 1#64),
    .bin 12 .eq (.var 0) (.imm 2#64),
    .bin 21 .eq (.var 1) (.imm 1#64),
    .bin 22 .eq (.var 1) (.imm 2#64),
    .bin 23 .eq (.var 1) (.imm 3#64),
    .bin 24 .eq (.var 1) (.imm 4#64),
    .bin 25 .eq (.var 1) (.imm 5#64),
    .bin 30 .or (.var 21) (.var 24),
    .bin 31 .or (.var 30) (.var 25),
    .bin 32 .or (.var 22) (.var 25),
    .bin 33 .or (.var 23) (.var 25),
    .ite 40 (.var 10)
      [] (.var 31)
      [.ite 41 (.var 11)
        [] (.var 32)
        [.ite 42 (.var 12)
          [] (.var 33)
          [] (.imm 0#64)]
        (.var 42)]
      (.var 41)
  ]
  ret := .var 40

private theorem bv64_toInt_eq_small {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 63) :
    (x.toInt = (n : Int)) ↔ (x = BitVec.ofNat 64 n) := by
  constructor
  · intro h
    have hlt : x.toNat < 2 ^ 64 := x.isLt
    rw [BitVec.toInt] at h
    split at h
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      omega
    · omega
  · intro h
    subst h
    rw [BitVec.toInt, BitVec.toNat_ofNat]
    have hmod : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    split
    · rfl
    · omega

private theorem bv64_beq_iff_toInt_small {x : BitVec 64} {n : Nat} (hn : n < 2 ^ 63) :
    (x == BitVec.ofNat 64 n) = decide (x.toInt = (n : Int)) := by
  by_cases h : x.toInt = (n : Int)
  · rw [decide_eq_true h]
    have heq : x = BitVec.ofNat 64 n := (bv64_toInt_eq_small hn).mp h
    simp [heq]
  · rw [decide_eq_false h]
    cases hbeq : (x == BitVec.ofNat 64 n)
    · rfl
    · exfalso
      exact h ((bv64_toInt_eq_small hn).mpr (eq_of_beq hbeq))

private theorem cond_one_zero_or (a b : Bool) :
    (cond a 1#64 0#64 ||| cond b 1#64 0#64) = cond (a || b) 1#64 0#64 := by
  cases a <;> cases b <;> rfl

private theorem cond_one_zero_ne_zero (b : Bool) :
    (cond b 1#64 0#64 != 0#64) = b := by
  cases b <;> rfl

/-- **Universal `NobleMemSem` Refinement for `kernels/fleet/onix_mesh_drop_fsm.nssa`**:
    For EVERY 64-bit `(fromS, toS)` and EVERY arbitrary initial memory `mem0`,
    evaluating `onixMeshDropMemProg` under `NobleMemSem.evalMemProgram` returns the EXACT
    `BitVec.ofInt 64 (dropTransition fromS.toInt toS.toInt)` and leaves `mem0` untouched! -/
theorem onix_mesh_drop_nssa_refines_model (fromS toS : BitVec 64) (mem0 : Mem) :
    let res := evalMemProgram onixMeshDropMemProg [fromS, toS] mem0
    res.retVal = BitVec.ofInt 64 (dropTransition fromS.toInt toS.toInt) ∧
    res.mem = mem0 := by
  dsimp only [evalMemProgram, onixMeshDropMemProg, evalMemStmts, evalMemStmt,
    initMemEnv, initMemEnvAux, evalMemOperand, lookupMemEnv, evalMemBinOp]
  have hf0 : (fromS == 0#64) = decide (fromS.toInt = 0) := bv64_beq_iff_toInt_small (n := 0) (by decide)
  have hf1 : (fromS == 1#64) = decide (fromS.toInt = 1) := bv64_beq_iff_toInt_small (n := 1) (by decide)
  have hf2 : (fromS == 2#64) = decide (fromS.toInt = 2) := bv64_beq_iff_toInt_small (n := 2) (by decide)
  have ht1 : (toS == 1#64) = decide (toS.toInt = 1) := bv64_beq_iff_toInt_small (n := 1) (by decide)
  have ht2 : (toS == 2#64) = decide (toS.toInt = 2) := bv64_beq_iff_toInt_small (n := 2) (by decide)
  have ht3 : (toS == 3#64) = decide (toS.toInt = 3) := bv64_beq_iff_toInt_small (n := 3) (by decide)
  have ht4 : (toS == 4#64) = decide (toS.toInt = 4) := bv64_beq_iff_toInt_small (n := 4) (by decide)
  have ht5 : (toS == 5#64) = decide (toS.toInt = 5) := bv64_beq_iff_toInt_small (n := 5) (by decide)
  simp only [cond_one_zero_or, cond_one_zero_ne_zero, condMem_same,
    hf0, hf1, hf2, ht1, ht2, ht3, ht4, ht5]
  refine ⟨?_, trivial⟩
  unfold dropTransition
  by_cases h0 : fromS.toInt = 0
  · simp only [h0, ↓reduceIte, decide_true, Bool.cond_true]
    by_cases ht : toS.toInt = 1 ∨ toS.toInt = 4 ∨ toS.toInt = 5
    · rcases ht with h | h | h <;> simp [h]
    · have ha : toS.toInt ≠ 1 := fun h => ht (Or.inl h)
      have hb : toS.toInt ≠ 4 := fun h => ht (Or.inr (Or.inl h))
      have hc : toS.toInt ≠ 5 := fun h => ht (Or.inr (Or.inr h))
      simp [ha, hb, hc]
  · simp only [h0, ↓reduceIte, decide_false, Bool.cond_false]
    by_cases h1 : fromS.toInt = 1
    · simp only [h1, ↓reduceIte, decide_true, Bool.cond_true]
      by_cases ht : toS.toInt = 2 ∨ toS.toInt = 5
      · rcases ht with h | h <;> simp [h]
      · have ha : toS.toInt ≠ 2 := fun h => ht (Or.inl h)
        have hb : toS.toInt ≠ 5 := fun h => ht (Or.inr h)
        simp [ha, hb]
    · simp only [h1, ↓reduceIte, decide_false, Bool.cond_false]
      by_cases h2 : fromS.toInt = 2
      · simp only [h2, ↓reduceIte, decide_true, Bool.cond_true]
        by_cases ht : toS.toInt = 3 ∨ toS.toInt = 5
        · rcases ht with h | h <;> simp [h]
        · have ha : toS.toInt ≠ 3 := fun h => ht (Or.inl h)
          have hb : toS.toInt ≠ 5 := fun h => ht (Or.inr h)
          simp [ha, hb]
      · simp [h2]

/-- End-to-end composed FSM DAG acyclicity directly over `NobleMemSem.evalMemProgram`. -/
theorem onix_mesh_drop_nssa_strictly_increasing (fromS toS : BitVec 64) (mem0 : Mem)
    (hAllow : (evalMemProgram onixMeshDropMemProg [fromS, toS] mem0).retVal = 1#64) :
    fromS.toInt < toS.toInt := by
  have href := (onix_mesh_drop_nssa_refines_model fromS toS mem0).1
  rw [hAllow] at href
  have hdrop : dropTransition fromS.toInt toS.toInt = 1 := by
    have hbin := drop_transition_range_binary fromS.toInt toS.toInt
    rcases hbin with h0 | h1
    · rw [h0] at href; exact absurd href (by decide)
    · exact h1
  exact drop_transition_strictly_increasing fromS.toInt toS.toInt hdrop

/-- End-to-end composed terminal-state absorption directly over `NobleMemSem.evalMemProgram`. -/
theorem onix_mesh_drop_nssa_terminal_absorbing (fromS toS : BitVec 64) (mem0 : Mem)
    (hTerm : fromS.toInt = 3 ∨ fromS.toInt = 4 ∨ fromS.toInt = 5) :
    (evalMemProgram onixMeshDropMemProg [fromS, toS] mem0).retVal = 0#64 := by
  rw [(onix_mesh_drop_nssa_refines_model fromS toS mem0).1,
      drop_transition_terminal_states_absorbing fromS.toInt toS.toInt hTerm]
  rfl

/-! ============================================================================
    SECTION 2: `kernels/fleet/rising_tide_promotion_gate.nssa` → `NobleMemSem.MemProgram`
    ============================================================================ -/

/-- Exact `NobleMemSem.MemProgram` representation of `rising_tide_promotion_gate`
    (`kernels/fleet/rising_tide_promotion_gate.nssa`).
    Positional args:
    `0 = required_mask`, `1 = verified_mask`, `2 = substituted_mask`,
    `3 = stale_mask`, `4 = empty_non_claims`, `5 = hardware_override`. -/
def risingTideGateMemProg : MemProgram where
  stmts := [
    .bin 10 .eq (.var 4) (.imm 0#64),
    .bin 11 .eq (.var 4) (.imm 1#64),
    .bin 12 .or (.var 10) (.var 11),
    .bin 13 .eq (.var 5) (.imm 0#64),
    .bin 14 .eq (.var 5) (.imm 1#64),
    .bin 15 .or (.var 13) (.var 14),
    .bin 16 .and (.var 12) (.var 15),
    .ite 50 (.var 16)
      [ .bin 20 .ne (.var 4) (.imm 0#64),
        .ite 51 (.var 20)
          [] (.imm (BitVec.ofInt 64 (-4)))
          [ .bin 21 .ne (.var 2) (.imm 0#64),
            .ite 52 (.var 21)
              [] (.imm (BitVec.ofInt 64 (-2)))
              [ .bin 22 .eq (.var 5) (.imm 1#64),
                .ite 53 (.var 22)
                  [] (.imm 0#64)
                  [ .bin 23 .ne (.var 3) (.imm 0#64),
                    .ite 54 (.var 23)
                      [] (.imm (BitVec.ofInt 64 (-3)))
                      [ .bin 24 .eq (.var 0) (.imm 0#64),
                        .ite 55 (.var 24)
                          [] (.imm (BitVec.ofInt 64 (-5)))
                          [ .bin 25 .and (.var 1) (.var 0),
                            .bin 26 .eq (.var 25) (.var 0),
                            .ite 56 (.var 26)
                              [] (.imm 0#64)
                              [] (.imm (BitVec.ofInt 64 (-1))) ]
                          (.var 56) ]
                      (.var 55) ]
                  (.var 54) ]
              (.var 53) ]
          (.var 52) ]
      (.var 51)
      [] (.imm (BitVec.ofInt 64 (-6)))
  ]
  ret := .var 50

private theorem uint64_le_one_iff_eq_zero_or_one (x : UInt64) :
    (x ≤ 1) ↔ (x = 0 ∨ x = 1) := by
  constructor
  · intro h
    have hnat : x.toBitVec.toNat ≤ (1 : UInt64).toBitVec.toNat := h
    have h1 : (1 : UInt64).toBitVec.toNat = 1 := rfl
    by_cases h0 : x.toBitVec.toNat = 0
    · left; exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)
    · right; exact UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by omega))
  · intro h
    rcases h with rfl | rfl <;> decide

private theorem bv_eq_uint64_iff (x y : UInt64) :
    (x.toBitVec == y.toBitVec) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · rw [decide_eq_false h]
    cases hb : (x.toBitVec == y.toBitVec)
    · rfl
    · exfalso; exact h (UInt64.eq_of_toBitVec_eq (eq_of_beq hb))

private theorem bv_ne_uint64_iff (x y : UInt64) :
    (x.toBitVec != y.toBitVec) = decide (x ≠ y) := by
  simp only [bne, bv_eq_uint64_iff]
  by_cases h : x = y <;> simp [h]

private theorem cond_one_zero_and (a b : Bool) :
    (cond a 1#64 0#64 &&& cond b 1#64 0#64) = cond (a && b) 1#64 0#64 := by
  cases a <;> cases b <;> rfl

/-- **Universal `NobleMemSem` Refinement for `kernels/fleet/rising_tide_promotion_gate.nssa`**:
    For EVERY 6-tuple of 64-bit register arguments and EVERY arbitrary initial memory `mem0`,
    evaluating `risingTideGateMemProg` under `NobleMemSem.evalMemProgram` returns the EXACT
    `BitVec.ofInt 64 (evalPromotionGate ⟨req, ver, sub, stale, nc, ov⟩)` and leaves `mem0` untouched! -/
theorem rising_tide_gate_nssa_refines_model
    (req ver sub stale nc ov : UInt64) (mem0 : Mem) :
    let inp : PromotionGateInput := ⟨req, ver, sub, stale, nc, ov⟩
    let res := evalMemProgram risingTideGateMemProg
      [req.toBitVec, ver.toBitVec, sub.toBitVec, stale.toBitVec, nc.toBitVec, ov.toBitVec] mem0
    res.retVal = BitVec.ofInt 64 (evalPromotionGate inp) ∧
    res.mem = mem0 := by
  dsimp only [evalMemProgram, risingTideGateMemProg, evalMemStmts, evalMemStmt,
    initMemEnv, initMemEnvAux, evalMemOperand, lookupMemEnv, evalMemBinOp]
  have hnc0 : (nc.toBitVec == 0#64) = decide (nc = 0) := bv_eq_uint64_iff nc 0
  have hnc1 : (nc.toBitVec == 1#64) = decide (nc = 1) := bv_eq_uint64_iff nc 1
  have hov0 : (ov.toBitVec == 0#64) = decide (ov = 0) := bv_eq_uint64_iff ov 0
  have hov1 : (ov.toBitVec == 1#64) = decide (ov = 1) := bv_eq_uint64_iff ov 1
  have hncNe : (nc.toBitVec != 0#64) = decide (nc ≠ 0) := bv_ne_uint64_iff nc 0
  have hsubNe : (sub.toBitVec != 0#64) = decide (sub ≠ 0) := bv_ne_uint64_iff sub 0
  have hstNe : (stale.toBitVec != 0#64) = decide (stale ≠ 0) := bv_ne_uint64_iff stale 0
  have hreq0 : (req.toBitVec == 0#64) = decide (req = 0) := bv_eq_uint64_iff req 0
  have hcov : ((ver.toBitVec &&& req.toBitVec) == req.toBitVec) =
      decide ((ver &&& req) = req) := bv_eq_uint64_iff (ver &&& req) req
  simp only [cond_one_zero_or, cond_one_zero_and, cond_one_zero_ne_zero, condMem_same,
    hnc0, hnc1, hov0, hov1, hncNe, hsubNe, hstNe, hreq0, hcov]
  have hFlagEq : ((decide (nc = 0) || decide (nc = 1)) && (decide (ov = 0) || decide (ov = 1))) =
      decide (nc ≤ 1 ∧ ov ≤ 1) := by
    by_cases hnc : nc ≤ 1 <;> by_cases hov : ov ≤ 1
    · have h1 := (uint64_le_one_iff_eq_zero_or_one nc).mp hnc
      have h2 := (uint64_le_one_iff_eq_zero_or_one ov).mp hov
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp [hnc, hov]
    · have h2a : ov ≠ 0 := fun h => hov ((uint64_le_one_iff_eq_zero_or_one ov).mpr (Or.inl h))
      have h2b : ov ≠ 1 := fun h => hov ((uint64_le_one_iff_eq_zero_or_one ov).mpr (Or.inr h))
      simp [h2a, h2b, hov]
    · have h1a : nc ≠ 0 := fun h => hnc ((uint64_le_one_iff_eq_zero_or_one nc).mpr (Or.inl h))
      have h1b : nc ≠ 1 := fun h => hnc ((uint64_le_one_iff_eq_zero_or_one nc).mpr (Or.inr h))
      simp [h1a, h1b, hnc]
    · have h1a : nc ≠ 0 := fun h => hnc ((uint64_le_one_iff_eq_zero_or_one nc).mpr (Or.inl h))
      have h1b : nc ≠ 1 := fun h => hnc ((uint64_le_one_iff_eq_zero_or_one nc).mpr (Or.inr h))
      simp [h1a, h1b, hnc]
  rw [hFlagEq]
  refine ⟨?_, trivial⟩
  unfold evalPromotionGate
  by_cases hfl : nc ≤ 1 ∧ ov ≤ 1
  · simp [hfl]
    by_cases hnc : nc = 0
    · simp [hnc]
      by_cases hsub : sub = 0
      · simp [hsub]
        by_cases hov : ov = 1
        · simp [hov]
        · simp [hov]
          by_cases hst : stale = 0
          · simp [hst]
            by_cases hreq : req = 0
            · simp [hreq]
            · simp [hreq]
              by_cases hc : (ver &&& req) = req <;> simp [hc]
          · simp [hst]
      · simp [hsub]
    · simp [hnc]
  · simp [hfl]

private theorem evalPromotionGate_ofInt_eq_zero_imp (inp : PromotionGateInput)
    (hEq : BitVec.ofInt 64 (evalPromotionGate inp) = 0#64) :
    evalPromotionGate inp = 0 := by
  have hrange := promotion_gate_return_code_exhaustive inp
  rcases hrange with h | h | h | h | h | h | h
  · exact h
  · rw [h] at hEq; exact absurd hEq (by decide)
  · rw [h] at hEq; exact absurd hEq (by decide)
  · rw [h] at hEq; exact absurd hEq (by decide)
  · rw [h] at hEq; exact absurd hEq (by decide)
  · rw [h] at hEq; exact absurd hEq (by decide)
  · rw [h] at hEq; exact absurd hEq (by decide)

/-- Anti-substitution law proved directly over `NobleMemSem.evalMemProgram` (even under break-glass). -/
theorem rising_tide_gate_nssa_substitution_always_denied
    (req ver sub stale nc ov : UInt64) (mem0 : Mem) (hSub : sub ≠ 0) :
    (evalMemProgram risingTideGateMemProg
      [req.toBitVec, ver.toBitVec, sub.toBitVec, stale.toBitVec, nc.toBitVec, ov.toBitVec] mem0).retVal ≠ 0#64 := by
  rw [(rising_tide_gate_nssa_refines_model req ver sub stale nc ov mem0).1]
  intro hEq
  have h0 := evalPromotionGate_ofInt_eq_zero_imp ⟨req, ver, sub, stale, nc, ov⟩ hEq
  exact hSub ((promotion_gate_admitted_sound ⟨req, ver, sub, stale, nc, ov⟩).mp h0).2.1

/-- Mandatory non-claims law proved directly over `NobleMemSem.evalMemProgram` (even under break-glass). -/
theorem rising_tide_gate_nssa_empty_non_claims_always_denied
    (req ver sub stale nc ov : UInt64) (mem0 : Mem) (hNc : nc ≠ 0) :
    (evalMemProgram risingTideGateMemProg
      [req.toBitVec, ver.toBitVec, sub.toBitVec, stale.toBitVec, nc.toBitVec, ov.toBitVec] mem0).retVal ≠ 0#64 := by
  rw [(rising_tide_gate_nssa_refines_model req ver sub stale nc ov mem0).1]
  intro hEq
  have h0 := evalPromotionGate_ofInt_eq_zero_imp ⟨req, ver, sub, stale, nc, ov⟩ hEq
  exact hNc ((promotion_gate_admitted_sound ⟨req, ver, sub, stale, nc, ov⟩).mp h0).1

/-! ============================================================================
    SECTION 3: Cryptographic Producer Composition Theorems (Audit L2 Closure)
    ============================================================================ -/

/-- Honest binding predicate: a signature slot's `sig_verified` field equals `1` only when
    the external cryptographic verifier `VerifyShardSig` actually verified `slot.shard_id`. -/
def SlotBoundToVerifier (VerifyShardSig : UInt32 → Prop) (slot : SigSlot) : Prop :=
  slot.sig_verified = 1 → VerifyShardSig slot.shard_id

/-- All 4 signature slots in `inp` are authentically produced by `VerifyShardSig`. -/
def QuorumSlotsBound (VerifyShardSig : UInt32 → Prop) (inp : QuorumInput) : Prop :=
  SlotBoundToVerifier VerifyShardSig inp.slot0 ∧
  SlotBoundToVerifier VerifyShardSig inp.slot1 ∧
  SlotBoundToVerifier VerifyShardSig inp.slot2 ∧
  SlotBoundToVerifier VerifyShardSig inp.slot3

private theorem uint32_le3_cases (a : UInt32) (ha : a ≤ 3) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  have hnat : a.toNat ≤ (3 : UInt32).toNat := ha
  have h3 : (3 : UInt32).toNat = 3 := rfl
  cases h0 : a.toNat with
  | zero => exact Or.inl (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))
  | succ k => cases k with
    | zero => exact Or.inr (Or.inl (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)))
    | succ k => cases k with
      | zero => exact Or.inr (Or.inr (Or.inl (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))))
      | succ k => cases k with
        | zero => exact Or.inr (Or.inr (Or.inr (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))))
        | succ _ => omega

private theorem uint64_or_and_distrib (a b c : UInt64) :
    ((a ||| b) &&& c) = ((a &&& c) ||| (b &&& c)) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> rfl

private theorem evalSlotStep_ok_bit (st : Int × UInt64) (slot : SigSlot)
    (VerifyShardSig : UInt32 → Prop)
    (hBound : SlotBoundToVerifier VerifyShardSig slot)
    (hPrev : ∀ s : UInt32, s ≤ 3 → (st.2 &&& ((1 : UInt64) <<< s.toUInt64)) ≠ 0 → VerifyShardSig s)
    (hOk : (evalSlotStep st slot).1 = 0) :
    ∀ s : UInt32, s ≤ 3 → ((evalSlotStep st slot).2 &&& ((1 : UInt64) <<< s.toUInt64)) ≠ 0 →
      VerifyShardSig s := by
  unfold evalSlotStep at hOk ⊢
  rcases st with ⟨dec, mask⟩
  dsimp only at hOk hPrev ⊢
  by_cases hDec : dec = 0
  · simp only [hDec, ↓reduceIte] at hOk ⊢
    by_cases hVer : slot.sig_verified = 1
    · simp only [hVer, ↓reduceIte] at hOk ⊢
      by_cases hId : slot.shard_id ≤ 3
      · simp only [hId, ↓reduceIte] at hOk ⊢
        by_cases hNew : (mask &&& ((1 : UInt64) <<< slot.shard_id.toUInt64)) = 0
        · simp only [hNew, ↓reduceIte] at hOk ⊢
          intro s hs hBit
          by_cases hEq : s = slot.shard_id
          · subst hEq; exact hBound hVer
          · apply hPrev s hs
            intro hZero
            apply hBit
            have hDisj : (((1 : UInt64) <<< slot.shard_id.toUInt64) &&& ((1 : UInt64) <<< s.toUInt64)) = 0 := by
              rcases uint32_le3_cases slot.shard_id hId with hA | hA | hA | hA <;>
              rcases uint32_le3_cases s hs with hB | hB | hB | hB <;>
              (rw [hA, hB] at hEq ⊢; first | exact absurd rfl hEq | decide)
            rw [uint64_or_and_distrib, hZero, hDisj]; decide
        · simp only [hNew, ↓reduceIte] at hOk
          exact absurd hOk (by decide)
      · simp only [hId, ↓reduceIte] at hOk
        exact absurd hOk (by decide)
    · simp only [hVer, ↓reduceIte] at hOk
      exact absurd hOk (by decide)
  · simp only [hDec, ↓reduceIte] at hOk

private theorem evalSlotStep_dec_sticky (st : Int × UInt64) (slot : SigSlot)
    (hOk : (evalSlotStep st slot).1 = 0) : st.1 = 0 := by
  unfold evalSlotStep at hOk
  rcases st with ⟨dec, mask⟩
  dsimp only at hOk ⊢
  by_cases hDec : dec = 0
  · exact hDec
  · simp only [hDec, ↓reduceIte] at hOk

private theorem evalSigSlots_bound_bits (VerifyShardSig : UInt32 → Prop) (inp : QuorumInput)
    (hBound : QuorumSlotsBound VerifyShardSig inp)
    (hOk : (evalSigSlots inp).1 = 0) :
    ∀ s : UInt32, s ≤ 3 → (distinctShardMask inp &&& ((1 : UInt64) <<< s.toUInt64)) ≠ 0 →
      VerifyShardSig s := by
  unfold distinctShardMask
  unfold evalSigSlots at hOk ⊢
  dsimp only at hOk ⊢
  let n := inp.sig_count.toNat
  let s0 := if 0 < n then evalSlotStep (0, 0) inp.slot0 else (0, 0)
  let s1 := if 1 < n then evalSlotStep s0 inp.slot1 else s0
  let s2 := if 2 < n then evalSlotStep s1 inp.slot2 else s1
  have hInvBase : ∀ s : UInt32, s ≤ 3 → ((0 : UInt64) &&& ((1 : UInt64) <<< s.toUInt64)) ≠ 0 →
      VerifyShardSig s := by
    intro s _ hne; exact absurd (by simp) hne
  have hs2Ok : s2.1 = 0 := by
    by_cases h3 : 3 < n
    · have h3' : (evalSlotStep s2 inp.slot3).1 = 0 := by simpa [n, s0, s1, s2, h3] using hOk
      exact evalSlotStep_dec_sticky s2 inp.slot3 h3'
    · simpa [n, s0, s1, s2, h3] using hOk
  have hs1Ok : s1.1 = 0 := by
    by_cases h2 : 2 < n
    · have h2' : (evalSlotStep s1 inp.slot2).1 = 0 := by simpa [s2, h2] using hs2Ok
      exact evalSlotStep_dec_sticky s1 inp.slot2 h2'
    · simpa [s2, h2] using hs2Ok
  have hs0Ok : s0.1 = 0 := by
    by_cases h1 : 1 < n
    · have h1' : (evalSlotStep s0 inp.slot1).1 = 0 := by simpa [s1, h1] using hs1Ok
      exact evalSlotStep_dec_sticky s0 inp.slot1 h1'
    · simpa [s1, h1] using hs1Ok
  have hInv0 : ∀ s : UInt32, s ≤ 3 → (s0.2 &&& ((1 : UInt64) <<< s.toUInt64)) ≠ 0 → VerifyShardSig s := by
    by_cases h0 : 0 < n
    · have h0' : (evalSlotStep (0, 0) inp.slot0).1 = 0 := by simpa [s0, h0] using hs0Ok
      simpa [s0, h0] using evalSlotStep_ok_bit (0, 0) inp.slot0 VerifyShardSig hBound.1 hInvBase h0'
    · simp [s0, h0]
  have hInv1 : ∀ s : UInt32, s ≤ 3 → (s1.2 &&& ((1 : UInt64) <<< s.toUInt64)) ≠ 0 → VerifyShardSig s := by
    by_cases h1 : 1 < n
    · have h1' : (evalSlotStep s0 inp.slot1).1 = 0 := by simpa [s1, h1] using hs1Ok
      simpa [s1, h1] using evalSlotStep_ok_bit s0 inp.slot1 VerifyShardSig hBound.2.1 hInv0 h1'
    · simpa [s1, h1] using hInv0
  have hInv2 : ∀ s : UInt32, s ≤ 3 → (s2.2 &&& ((1 : UInt64) <<< s.toUInt64)) ≠ 0 → VerifyShardSig s := by
    by_cases h2 : 2 < n
    · have h2' : (evalSlotStep s1 inp.slot2).1 = 0 := by simpa [s2, h2] using hs2Ok
      simpa [s2, h2] using evalSlotStep_ok_bit s1 inp.slot2 VerifyShardSig hBound.2.2.1 hInv1 h2'
    · simpa [s2, h2] using hInv1
  by_cases h3 : 3 < n
  · have h3' : (evalSlotStep s2 inp.slot3).1 = 0 := by simpa [n, s0, s1, s2, h3] using hOk
    simpa [n, s0, s1, s2, h3] using evalSlotStep_ok_bit s2 inp.slot3 VerifyShardSig hBound.2.2.2 hInv2 h3'
  · simpa [n, s0, s1, s2, h3] using hInv2

private theorem mask_bit_nonzero_of_shift (mask : UInt64) (k : UInt32) (hk : k ≤ 3)
    (h1 : ((mask >>> k.toUInt64) &&& 1).toNat = 1) :
    (mask &&& ((1 : UInt64) <<< k.toUInt64)) ≠ 0 := by
  intro hzero
  have hCheck : ∀ (s : Nat) (u : UInt64), u.toNat = s → s ≤ 3 →
      ((mask >>> u) &&& 1).toNat = 1 → (mask &&& ((1 : UInt64) <<< u)) = 0 → False := by
    intro s u hu hs hOne hZ
    have hMod : u.toNat % 64 = s := by rw [hu]; exact Nat.mod_eq_of_lt (by omega)
    have hBit1 : ((mask >>> u) &&& 1).toBitVec.getLsbD 0 = true := by
      have hbv : ((mask >>> u) &&& 1).toBitVec = 1#64 := BitVec.eq_of_toNat_eq hOne
      rw [hbv]; rfl
    have hBit0 : (mask &&& ((1 : UInt64) <<< u)).toBitVec.getLsbD s = false := by
      rw [hZ]; simp
    have hMaskTrue : mask.toBitVec.getLsbD s = true := by
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftRight, BitVec.getLsbD_and] at hBit1
      simpa [hMod] using hBit1
    have hMaskFalse : mask.toBitVec.getLsbD s = false := by
      simp only [UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_and] at hBit0
      have hShiftBit : (UInt64.toBitVec 1 <<< (u.toBitVec % 64)).getLsbD s = true := by
        have huEq : u = UInt64.ofNat s :=
          UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
            have huBv : u.toBitVec.toNat = s := hu
            rw [huBv]; simp [Nat.mod_eq_of_lt (by omega : s < 2 ^ 64)]))
        rw [huEq]
        have hsCases : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
        rcases hsCases with rfl | rfl | rfl | rfl <;> decide
      rw [hShiftBit, Bool.and_true] at hBit0
      exact hBit0
    rw [hMaskTrue] at hMaskFalse
    exact absurd hMaskFalse (by decide)
  rcases uint32_le3_cases k hk with rfl | rfl | rfl | rfl
  · exact hCheck 0 0 rfl (by decide) h1 hzero
  · exact hCheck 1 1 rfl (by decide) h1 hzero
  · exact hCheck 2 2 rfl (by decide) h1 hzero
  · exact hCheck 3 3 rfl (by decide) h1 hzero

private theorem popcount4_ge2_exists_two_bits (mask : UInt64) (h : 2 ≤ popcount4 mask) :
    ∃ s1 s2 : UInt32, s1 ≠ s2 ∧ s1 ≤ 3 ∧ s2 ≤ 3 ∧
      (mask &&& ((1 : UInt64) <<< s1.toUInt64)) ≠ 0 ∧
      (mask &&& ((1 : UInt64) <<< s2.toUInt64)) ≠ 0 := by
  unfold popcount4 at h
  have hb0_le : (mask &&& 1).toNat ≤ 1 := by
    have : (mask.toBitVec &&& 1#64).toNat ≤ 1 := by
      rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
    exact this
  have hb1_le : ((mask >>> 1) &&& 1).toNat ≤ 1 := by
    have : ((mask >>> 1).toBitVec &&& 1#64).toNat ≤ 1 := by
      rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
    exact this
  have hb2_le : ((mask >>> 2) &&& 1).toNat ≤ 1 := by
    have : ((mask >>> 2).toBitVec &&& 1#64).toNat ≤ 1 := by
      rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
    exact this
  have hb3_le : ((mask >>> 3) &&& 1).toNat ≤ 1 := by
    have : ((mask >>> 3).toBitVec &&& 1#64).toNat ≤ 1 := by
      rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
    exact this
  by_cases c0 : (mask &&& 1).toNat = 1
  · by_cases c1 : ((mask >>> 1) &&& 1).toNat = 1
    · exact ⟨0, 1, by decide, by decide, by decide,
        mask_bit_nonzero_of_shift mask 0 (by decide) c0,
        mask_bit_nonzero_of_shift mask 1 (by decide) c1⟩
    · by_cases c2 : ((mask >>> 2) &&& 1).toNat = 1
      · exact ⟨0, 2, by decide, by decide, by decide,
          mask_bit_nonzero_of_shift mask 0 (by decide) c0,
          mask_bit_nonzero_of_shift mask 2 (by decide) c2⟩
      · have c3 : ((mask >>> 3) &&& 1).toNat = 1 := by omega
        exact ⟨0, 3, by decide, by decide, by decide,
          mask_bit_nonzero_of_shift mask 0 (by decide) c0,
          mask_bit_nonzero_of_shift mask 3 (by decide) c3⟩
  · by_cases c1 : ((mask >>> 1) &&& 1).toNat = 1
    · by_cases c2 : ((mask >>> 2) &&& 1).toNat = 1
      · exact ⟨1, 2, by decide, by decide, by decide,
          mask_bit_nonzero_of_shift mask 1 (by decide) c1,
          mask_bit_nonzero_of_shift mask 2 (by decide) c2⟩
      · have c3 : ((mask >>> 3) &&& 1).toNat = 1 := by omega
        exact ⟨1, 3, by decide, by decide, by decide,
          mask_bit_nonzero_of_shift mask 1 (by decide) c1,
          mask_bit_nonzero_of_shift mask 3 (by decide) c3⟩
    · have c2 : ((mask >>> 2) &&& 1).toNat = 1 := by omega
      have c3 : ((mask >>> 3) &&& 1).toNat = 1 := by omega
      exact ⟨2, 3, by decide, by decide, by decide,
        mask_bit_nonzero_of_shift mask 2 (by decide) c2,
        mask_bit_nonzero_of_shift mask 3 (by decide) c3⟩

private theorem ite_eq_zero_of_ne {p : Prop} [Decidable p] {a b : Int}
    (hb : b ≠ 0) (h : (if p then a else b) = 0) : p ∧ a = 0 := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; exact absurd h hb

private theorem evalQuorumAuth_ok_slots_ok (inp : QuorumInput) (hOk : evalQuorumAuth inp = 0) :
    (evalSigSlots inp).1 = 0 ∧
    (inp.action_tier = 0 → (distinctShardMask inp &&& 1) ≠ 0) ∧
    (inp.action_tier = 2 → 2 ≤ popcount4 (distinctShardMask inp)) := by
  unfold evalQuorumAuth at hOk
  have ⟨_, hOk⟩ := ite_eq_zero_of_ne (by decide) hOk
  have ⟨_, hOk⟩ := ite_eq_zero_of_ne (by decide) hOk
  have ⟨_, hOk⟩ := ite_eq_zero_of_ne (by decide) hOk
  have ⟨_, hOk⟩ := ite_eq_zero_of_ne (by decide) hOk
  have ⟨_, hOk⟩ := ite_eq_zero_of_ne (by decide) hOk
  have ⟨_, hOk⟩ := ite_eq_zero_of_ne (by decide) hOk
  have ⟨_, hOk⟩ := ite_eq_zero_of_ne (by decide) hOk
  dsimp only at hOk
  by_cases hSlot : (evalSigSlots inp).1 = 0
  · refine ⟨hSlot, ?_, ?_⟩
    · intro ht0
      simp only [hSlot, ht0, ↓reduceIte] at hOk
      by_cases hm : (evalSigSlots inp).2 &&& 1 ≠ 0
      · exact hm
      · simp only [hm, ↓reduceIte] at hOk
        have h11 : (-11 : Int) ≠ 0 := by decide
        simp only [h11, ↓reduceIte] at hOk
    · intro ht2
      simp only [hSlot, ht2, ↓reduceIte] at hOk
      have h2ne0 : (2 : UInt64) ≠ 0 := by decide
      have h2ne1 : (2 : UInt64) ≠ 1 := by decide
      simp only [h2ne0, h2ne1, ↓reduceIte] at hOk
      by_cases hp : 2 ≤ popcount4 (evalSigSlots inp).2
      · exact hp
      · simp only [hp, ↓reduceIte] at hOk
        have h13 : (-13 : Int) ≠ 0 := by decide
        simp only [h13, ↓reduceIte] at hOk
  · simp only [hSlot, ↓reduceIte] at hOk

/-- **Cryptographic Quorum Producer Composition Theorem (`quorum_auth_composed_with_verified_sig_producer`)**:
    When signature slots are populated by ANY cryptographic verifier `VerifyShardSig : UInt32 → Prop`,
    acceptance by `evalQuorumAuth` guarantees:
    - Tier 0 (`CONTINUITY`): primary hardware shard `0` was cryptographically verified (`VerifyShardSig 0`).
    - Tier 2 (`ROOT_CRITICAL`): at least TWO DISTINCT hardware shards `s1 ≠ s2` (`s1, s2 ≤ 3`) were
      independently cryptographically verified (`VerifyShardSig s1 ∧ VerifyShardSig s2`)! -/
theorem quorum_auth_composed_with_verified_sig_producer
    (VerifyShardSig : UInt32 → Prop) (inp : QuorumInput)
    (hBound : QuorumSlotsBound VerifyShardSig inp)
    (hAdmit : evalQuorumAuth inp = 0) :
    (inp.action_tier = 0 → VerifyShardSig 0) ∧
    (inp.action_tier = 2 →
      ∃ s1 s2 : UInt32, s1 ≠ s2 ∧ s1 ≤ 3 ∧ s2 ≤ 3 ∧
        VerifyShardSig s1 ∧ VerifyShardSig s2) := by
  obtain ⟨hSlotOk, hT0, hT2⟩ := evalQuorumAuth_ok_slots_ok inp hAdmit
  have hBits := evalSigSlots_bound_bits VerifyShardSig inp hBound hSlotOk
  refine ⟨?_, ?_⟩
  · intro ht0
    exact hBits 0 (by decide) (hT0 ht0)
  · intro ht2
    obtain ⟨s1, s2, hne, h1, h2, hb1, hb2⟩ := popcount4_ge2_exists_two_bits _ (hT2 ht2)
    exact ⟨s1, s2, hne, h1, h2, hBits s1 h1 hb1, hBits s2 h2 hb2⟩

/-- **Cryptographic Mantle Seal Producer Composition Theorem (`mantle_seal_composed_with_crypto_producers`)**:
    When `sig_verified` and `uki_pcr_verified` are authentically populated by external cryptographic
    verifiers (`VerifyMantleSig`, `VerifyUkiPcr`), default-policy (`flags = 0`) admission by
    `evalMantleSeal` guarantees ALL FIVE invariants end-to-end:
    1. `VerifyMantleSig`,
    2. `VerifyUkiPcr`,
    3. Distinct non-zero double-build builders (`builder_a ≠ 0 ∧ builder_b ≠ 0 ∧ builder_a ≠ builder_b`),
    4. Bit-identical 256-bit NAR digests (`nar_a = nar_b`), and
    5. Zero Nix binary in the closure (`closure_has_nix_binary = 0`)! -/
theorem mantle_seal_composed_with_crypto_producers
    (VerifyMantleSig VerifyUkiPcr : Prop) (inp : MantleSealInput)
    (hSigBound : inp.sig_verified = 1 → VerifyMantleSig)
    (hPcrBound : inp.uki_pcr_verified = 1 → VerifyUkiPcr)
    (hFlags : inp.flags = 0)
    (hAdmit : evalMantleSeal inp = 0) :
    VerifyMantleSig ∧
    VerifyUkiPcr ∧
    inp.builder_a ≠ 0 ∧ inp.builder_b ≠ 0 ∧ inp.builder_a ≠ inp.builder_b ∧
    inp.nar_a = inp.nar_b ∧
    inp.closure_has_nix_binary = 0 := by
  have hZeroNix := mantle_seal_zero_nix_enforced inp hAdmit (by rw [hFlags]; rfl)
  have hDbl := mantle_seal_double_build_distinct_and_equal inp hAdmit (by rw [hFlags]; rfl)
  have hPcrAndSig : inp.uki_pcr_verified = 1 ∧ inp.sig_verified = 1 := by
    unfold evalMantleSeal at hAdmit
    have ⟨_, hAdmit⟩ := ite_eq_zero_of_ne (by decide) hAdmit
    have ⟨_, hAdmit⟩ := ite_eq_zero_of_ne (by decide) hAdmit
    have ⟨_, hAdmit⟩ := ite_eq_zero_of_ne (by decide) hAdmit
    have ⟨_, hAdmit⟩ := ite_eq_zero_of_ne (by decide) hAdmit
    have ⟨hPcr, hAdmit⟩ := ite_eq_zero_of_ne (by decide) hAdmit
    have ⟨_, hAdmit⟩ := ite_eq_zero_of_ne (by decide) hAdmit
    have ⟨_, hAdmit⟩ := ite_eq_zero_of_ne (by decide) hAdmit
    have ⟨hSig, _⟩ := ite_eq_zero_of_ne (by decide) hAdmit
    exact ⟨hPcr, hSig⟩
  exact ⟨hSigBound hPcrAndSig.2, hPcrBound hPcrAndSig.1,
    hDbl.1, hDbl.2.1, hDbl.2.2.1, hDbl.2.2.2, hZeroNix⟩

end FleetStoreWorldRefineProof

#print axioms FleetStoreWorldRefineProof.onix_mesh_drop_nssa_refines_model
#print axioms FleetStoreWorldRefineProof.onix_mesh_drop_nssa_strictly_increasing
#print axioms FleetStoreWorldRefineProof.onix_mesh_drop_nssa_terminal_absorbing
#print axioms FleetStoreWorldRefineProof.rising_tide_gate_nssa_refines_model
#print axioms FleetStoreWorldRefineProof.rising_tide_gate_nssa_substitution_always_denied
#print axioms FleetStoreWorldRefineProof.rising_tide_gate_nssa_empty_non_claims_always_denied
#print axioms FleetStoreWorldRefineProof.quorum_auth_composed_with_verified_sig_producer
#print axioms FleetStoreWorldRefineProof.mantle_seal_composed_with_crypto_producers
