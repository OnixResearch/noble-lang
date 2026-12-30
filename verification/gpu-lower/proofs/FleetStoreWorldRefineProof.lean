import NobleMemSem
import FleetOnixMeshFsmProof
import FleetRisingTideProof
import FleetAntiLockoutProof
import FleetQuorumAuthProof
import FleetMantleSealProof

/-!
# FleetStoreWorldRefineProof — `NobleMemSem` AST Refinement & Cryptographic Producer Composition

Closes **Audit L1** and **Audit L2** for all FIVE Fleet Security TCB proofs in pure Lean 4.35:

1. **`NobleMemSem` `.nssa` Refinement for all 5 Fleet Kernels:**
   - `onix_mesh_drop_nssa_refines_model` (`kernels/fleet/onix_mesh_drop_fsm.nssa`)
   - `rising_tide_gate_nssa_refines_model` (`kernels/fleet/rising_tide_promotion_gate.nssa`)
   - `onixos_rescue_guard_nssa_refines_model` (`kernels/fleet/onixos_rescue_guard.nssa`)
   - `aspen_quorum_auth_nssa_refines_model` (`kernels/fleet/aspen_quorum_auth.nssa`)
   - `mantle_seal_verify_nssa_refines_model` (`kernels/fleet/mantle_seal_verify.nssa`)
   Encodes the exact literal `NobleMemSem.MemProgram` ASTs matching every opcode, buffer offset,
   constant, loop bound, and branch in `kernels/fleet/*.nssa`, and proves universal behavioral
   refinement (`evalMemProgram prog args mem0`) for ALL 64-bit register inputs and ALL arbitrary
   initial memories `mem0 : Mem`, PLUS strict memory non-interference (`res.mem = mem0` for pure
   kernels, `memFramePreserved mem0 res.mem [(audit, 32#64)]` for buffer-reading/audit-writing
   kernels, and read-only request-buffer preservation when disjoint from `%audit`).
   Composes directly with all Fleet model security theorems over `NobleMemSem.evalMemProgram`.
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
open FleetAntiLockoutProof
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

/-! ============================================================================
    SECTION 4: Shared `NobleMemSem` Unsigned-Compare, U32-Load & Audit-Frame Helpers
    ============================================================================ -/

private theorem evalMemStmts_append (st : MemExecState) (xs ys : List MemStmt) :
    evalMemStmts st (xs ++ ys) = evalMemStmts (evalMemStmts st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x rest ih => exact ih (evalMemStmt st x)

/-- Sign-bit toggle constant `2^63` for exact unsigned `i64.ule` / `i64.ult` lowering in `NobleMemSem`. -/
def signBit64 : BitVec 64 := 0x8000000000000000#64

/-- Exact `NobleMemSem` encoding of `i64.ule lhs, rhs` via sign-bit toggle + signed `.le`. -/
def emitUle (t1 t2 dst : Nat) (lhs rhs : MemOperand) : List MemStmt :=
  [ .bin t1 .xor lhs (.imm signBit64),
    .bin t2 .xor rhs (.imm signBit64),
    .bin dst .le (.var t1) (.var t2) ]

/-- Exact `NobleMemSem` encoding of `i64.ult lhs, rhs` via sign-bit toggle + signed `.lt`. -/
def emitUlt (t1 t2 dst : Nat) (lhs rhs : MemOperand) : List MemStmt :=
  [ .bin t1 .xor lhs (.imm signBit64),
    .bin t2 .xor rhs (.imm signBit64),
    .bin dst .lt (.var t1) (.var t2) ]

private theorem nat_xor_two_pow (k n : Nat) (hn : n < 2 ^ (k + 1)) :
    n ^^^ 2 ^ k = if n < 2 ^ k then n + 2 ^ k else n - 2 ^ k := by
  have hpowPos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_two]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hlt : n < 2 ^ k
  · simp only [hlt, ↓reduceIte]
    by_cases hik : i = k
    · subst hik
      rw [Nat.testBit_two_pow, decide_eq_true rfl]
      have hb0 : n.testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
      have hdiv1 : (n + 2 ^ i) / 2 ^ i = 1 := by
        rw [Nat.add_div_right n hpowPos, Nat.div_eq_of_lt hlt]
      have hb1 : (n + 2 ^ i).testBit i = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv1]; rfl
      rw [hb0, hb1]; rfl
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm hik), Bool.xor_false]
      by_cases hiLt : i < k
      · have hdiv : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        rcases hdiv with ⟨m, hm⟩
        have hm' : 2 ^ k = 2 ^ i * (2 * m) := by
          calc 2 ^ k = 2 ^ (i + 1) * m := hm
            _ = 2 ^ i * 2 * m := by rw [Nat.pow_succ]
            _ = 2 ^ i * (2 * m) := by rw [Nat.mul_assoc]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hm',
            Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
        simp [Nat.add_mod]
      · have hge : k + 1 ≤ i := by omega
        have hp1 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
        have hx0 : n / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        have hx1 : (n + 2 ^ k) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hx0, hx1]
  · simp only [hlt, ↓reduceIte]
    have hgeK : 2 ^ k ≤ n := Nat.le_of_not_lt hlt
    have hsubLt : n - 2 ^ k < 2 ^ k := by omega
    by_cases hik : i = k
    · subst hik
      rw [Nat.testBit_two_pow, decide_eq_true rfl]
      have hsplit : n = (n - 2 ^ i) + 2 ^ i := by omega
      have hdiv1 : n / 2 ^ i = 1 := by
        rw [hsplit, Nat.add_div_right _ hpowPos, Nat.div_eq_of_lt hsubLt]
      have hb1 : n.testBit i = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv1]; rfl
      have hb0 : (n - 2 ^ i).testBit i = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hsubLt]; rfl
      rw [hb1, hb0]; rfl
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm hik), Bool.xor_false]
      by_cases hiLt : i < k
      · have hdiv : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (by omega)
        rcases hdiv with ⟨m, hm⟩
        have hm' : 2 ^ k = 2 ^ i * (2 * m) := by
          calc 2 ^ k = 2 ^ (i + 1) * m := hm
            _ = 2 ^ i * 2 * m := by rw [Nat.pow_succ]
            _ = 2 ^ i * (2 * m) := by rw [Nat.mul_assoc]
        have hsplit : n = (n - 2 ^ k) + 2 ^ k := by omega
        have hdiv_eq : n / 2 ^ i = (n - 2 ^ k) / 2 ^ i + 2 * m := by
          calc n / 2 ^ i
              = ((n - 2 ^ k) + 2 ^ k) / 2 ^ i := congrArg (· / 2 ^ i) hsplit
            _ = ((n - 2 ^ k) + 2 ^ i * (2 * m)) / 2 ^ i := by rw [hm']
            _ = (n - 2 ^ k) / 2 ^ i + 2 * m := Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv_eq]
        simp [Nat.add_mod]
      · have hge : k + 1 ≤ i := by omega
        have hp1 : 2 ^ (k + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
        have hx0 : n / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        have hx1 : (n - 2 ^ k) / 2 ^ i = 0 := Nat.div_eq_of_lt (by omega)
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hx0, hx1]

private theorem bv64_toNat_xor_signBit (x : BitVec 64) :
    (x ^^^ signBit64).toNat = if x.toNat < 2 ^ 63 then x.toNat + 2 ^ 63 else x.toNat - 2 ^ 63 := by
  have hs : signBit64.toNat = 2 ^ 63 := rfl
  rw [BitVec.toNat_xor, hs]
  exact nat_xor_two_pow 63 x.toNat x.isLt

private theorem bv64_toInt_xor_signBit (x : BitVec 64) :
    (x ^^^ signBit64).toInt = (x.toNat : Int) - 2 ^ 63 := by
  have hx : x.toNat < 2 ^ 64 := x.isLt
  rw [BitVec.toInt, bv64_toNat_xor_signBit x]
  by_cases hlt : x.toNat < 2 ^ 63
  · simp only [hlt, ↓reduceIte]
    have hge : ¬ (2 * (x.toNat + 2 ^ 63) < 2 ^ 64) := by omega
    simp only [hge, ↓reduceIte]; omega
  · simp only [hlt, ↓reduceIte]
    have hlt2 : 2 * (x.toNat - 2 ^ 63) < 2 ^ 64 := by omega
    simp only [hlt2, ↓reduceIte]; omega

private theorem bv64_sle_xor_signBit (a b : BitVec 64) :
    BitVec.sle (a ^^^ signBit64) (b ^^^ signBit64) = BitVec.ule a b := by
  rw [BitVec.sle, BitVec.ule, bv64_toInt_xor_signBit, bv64_toInt_xor_signBit]
  by_cases h : a.toNat ≤ b.toNat
  · rw [decide_eq_true (by omega), decide_eq_true h]
  · rw [decide_eq_false (by omega), decide_eq_false h]

private theorem bv64_slt_xor_signBit (a b : BitVec 64) :
    BitVec.slt (a ^^^ signBit64) (b ^^^ signBit64) = BitVec.ult a b := by
  rw [BitVec.slt, BitVec.ult, bv64_toInt_xor_signBit, bv64_toInt_xor_signBit]
  by_cases h : a.toNat < b.toNat
  · rw [decide_eq_true (by omega), decide_eq_true h]
  · rw [decide_eq_false (by omega), decide_eq_false h]

private theorem bv_ule_uint64_iff (x y : UInt64) :
    BitVec.ule x.toBitVec y.toBitVec = decide (x ≤ y) := by
  simp only [BitVec.ule, UInt64.le_iff_toNat_le, UInt64.toNat]

private theorem bv_ult_uint64_iff (x y : UInt64) :
    BitVec.ult x.toBitVec y.toBitVec = decide (x < y) := by
  simp only [BitVec.ult, UInt64.lt_iff_toNat_lt, UInt64.toNat]

private theorem uint64_ofBitVec_toBitVec (v : BitVec 64) :
    (UInt64.ofBitVec v).toBitVec = v := rfl

private theorem bv_eq_ofBitVec_iff (x y : BitVec 64) :
    (x == y) = decide (UInt64.ofBitVec x = UInt64.ofBitVec y) :=
  bv_eq_uint64_iff (UInt64.ofBitVec x) (UInt64.ofBitVec y)

private theorem bv_ne_ofBitVec_iff (x y : BitVec 64) :
    (x != y) = decide (UInt64.ofBitVec x ≠ UInt64.ofBitVec y) :=
  bv_ne_uint64_iff (UInt64.ofBitVec x) (UInt64.ofBitVec y)

private theorem inRangeSpanB_audit_u64 (audit off : BitVec 64) (hoff : off.toNat + 8 ≤ 32) :
    inAnyRangeSpanB (audit + off) 8 [(audit, 32#64)] = true := by
  have hsub : (audit + off) - audit = off := by
    rw [BitVec.add_comm]; exact BitVec.add_sub_cancel off audit
  have h32sub8 : (32#64 - 8#64 : BitVec 64).toNat = 24 := rfl
  simp only [inAnyRangeSpanB, inRangeSpanB, hsub, Bool.or_false, Bool.and_eq_true,
    BitVec.ule, BitVec.toNat_ofNat, h32sub8, decide_eq_true_eq]
  omega

private theorem audit4_stores_preserve_frame (mem0 : Mem) (audit w0 w1 w2 w3 : BitVec 64) :
    memFramePreserved mem0
      (writeU64 (writeU64 (writeU64 (writeU64 mem0
        (audit + 0#64) w0) (audit + 8#64) w1) (audit + 16#64) w2) (audit + 24#64) w3)
      [(audit, 32#64)] := by
  apply writeU64_preserves_frame _ (inRangeSpanB_audit_u64 audit 24#64 (by decide))
  apply writeU64_preserves_frame _ (inRangeSpanB_audit_u64 audit 16#64 (by decide))
  apply writeU64_preserves_frame _ (inRangeSpanB_audit_u64 audit 8#64 (by decide))
  exact writeU64_preserves_frame (memFramePreserved_refl mem0 _)
    (inRangeSpanB_audit_u64 audit 0#64 (by decide))

private theorem eval_audit4_stores (st : MemExecState) (mem0 : Mem)
    (v0 v1 v2 v3 : Nat) (audit ret : BitVec 64)
    (hMem : st.mem = mem0)
    (hAud : lookupMemEnv st.env 1 = audit)
    (hRet : lookupMemEnv st.env v0 = ret) :
    let fin := evalMemStmts st
      [ .bufStore (.var 1) (.imm 0#64) (.var v0),
        .bufStore (.var 1) (.imm 1#64) (.var v1),
        .bufStore (.var 1) (.imm 2#64) (.var v2),
        .bufStore (.var 1) (.imm 3#64) (.var v3) ]
    lookupMemEnv fin.env v0 = ret ∧
    memFramePreserved mem0 fin.mem [(audit, 32#64)] := by
  dsimp only [evalMemStmts, evalMemStmt, evalMemOperand]
  rw [hMem, hAud, hRet]
  have h0 : (0#64 <<< 3#64 : BitVec 64) = 0#64 := rfl
  have h1 : (1#64 <<< 3#64 : BitVec 64) = 8#64 := rfl
  have h2 : (2#64 <<< 3#64 : BitVec 64) = 16#64 := rfl
  have h3 : (3#64 <<< 3#64 : BitVec 64) = 24#64 := rfl
  simp only [h0, h1, h2, h3]
  exact ⟨trivial, audit4_stores_preserve_frame mem0 audit _ _ _ _⟩

private theorem memFramePreserved_disjoint_req_untouched (mem0 mem1 : Mem)
    (req audit reqLen : BitVec 64)
    (hFrame : memFramePreserved mem0 mem1 [(audit, 32#64)])
    (hwReq : noWrapB (req, reqLen) = true)
    (hwAudit : noWrapB (audit, 32#64) = true)
    (hDisj : rangesDisjointB (req, reqLen) (audit, 32#64) = true) :
    ∀ addr : BitVec 64, inRange addr (req, reqLen) → mem1 addr = mem0 addr := by
  intro addr hInReq
  apply hFrame addr
  intro r hr
  simp only [List.mem_singleton] at hr
  subst hr
  exact rangesDisjointB_sound (req, reqLen) (audit, 32#64) addr hwReq hwAudit hDisj hInReq

/-! ============================================================================
    SECTION 5: `kernels/fleet/onixos_rescue_guard.nssa` → `NobleMemSem.MemProgram`
    ============================================================================ -/

/-- Extract the exact `RescueGuardInput` descriptor from byte-addressed memory `mem0` at
    `[req, req + 64)` plus positional scalar arguments `reqLen` and `flags`. -/
def rescueGuardInputOfMem (mem0 : Mem) (req reqLen flags : BitVec 64) : RescueGuardInput where
  req_len := reqLen.toInt
  mutation_kind := UInt64.ofBitVec (readU64 mem0 (req + 0#64))
  protected_allowlist_mask := UInt64.ofBitVec (readU64 mem0 (req + 8#64))
  target_disable_mask := UInt64.ofBitVec (readU64 mem0 (req + 16#64))
  remaining_rescue_channels := UInt64.ofBitVec (readU64 mem0 (req + 24#64))
  gc_targets_blessed_or_current := UInt64.ofBitVec (readU64 mem0 (req + 32#64))
  has_boot_bless_watchdog := UInt64.ofBitVec (readU64 mem0 (req + 40#64))
  iphone_se_quorum_preserved := UInt64.ofBitVec (readU64 mem0 (req + 48#64))
  reserved_zero := UInt64.ofBitVec (readU64 mem0 (req + 56#64))
  flags := UInt64.ofBitVec flags

/-- Inner Steps 1..8 of `kernels/fleet/onixos_rescue_guard.nssa` (lines 76-155),
    reading `%req` (var 0) and `%flags` (var 3) and producing `%decision` (var 90),
    `%violated_mask` (var 91), `%rem_ch` (var 13), and `%kind` (var 10). -/
def onixosRescueGuardBodyStmts : List MemStmt :=
  [ .bufLoad 10 (.var 0) (.imm 0#64),
    .bufLoad 11 (.var 0) (.imm 1#64),
    .bufLoad 12 (.var 0) (.imm 2#64),
    .bufLoad 13 (.var 0) (.imm 3#64),
    .bufLoad 14 (.var 0) (.imm 4#64),
    .bufLoad 15 (.var 0) (.imm 5#64),
    .bufLoad 16 (.var 0) (.imm 6#64),
    .bufLoad 17 (.var 0) (.imm 7#64) ] ++
  emitUle 20 21 22 (.imm 1#64) (.var 10) ++
  emitUle 23 24 25 (.var 10) (.imm 4#64) ++
  [ .bin 26 .and (.var 22) (.var 25),
    .iteMulti [90, 91] (.var 26)
      [ .bin 27 .and (.var 11) (.imm 63#64),
        .bin 28 .eq (.var 27) (.imm 63#64),
        .iteMulti [88, 89] (.var 28)
          [ .bin 29 .and (.var 12) (.var 11),
            .bin 30 .eq (.var 29) (.imm 0#64),
            .iteMulti [86, 87] (.var 30)
              (emitUle 31 32 33 (.imm 2#64) (.var 13) ++
                [ .iteMulti [84, 85] (.var 33)
                    [ .bin 34 .eq (.var 14) (.imm 0#64),
                      .iteMulti [82, 83] (.var 34)
                        [ .bin 35 .eq (.var 10) (.imm 3#64),
                          .bin 36 .eq (.var 15) (.imm 1#64),
                          .bin 37 .or (.var 35) (.var 36),
                          .iteMulti [80, 81] (.var 37)
                            [ .bin 38 .eq (.var 16) (.imm 1#64),
                              .iteMulti [78, 79] (.var 38)
                                [ .bin 39 .or (.var 17) (.var 3),
                                  .bin 40 .eq (.var 39) (.imm 0#64),
                                  .iteMulti [76, 77] (.var 40)
                                    [] [.imm 0#64, .imm 0#64]
                                    [] [.imm (BitVec.ofInt 64 (-8)), .imm 0#64] ]
                                [.var 76, .var 77]
                                [] [.imm (BitVec.ofInt 64 (-7)), .imm 0#64] ]
                            [.var 78, .var 79]
                            [] [.imm (BitVec.ofInt 64 (-6)), .imm 0#64] ]
                        [.var 80, .var 81]
                        [] [.imm (BitVec.ofInt 64 (-5)), .imm 0#64] ]
                    [.var 82, .var 83]
                    [] [.imm (BitVec.ofInt 64 (-4)), .imm 0#64] ])
              [.var 84, .var 85]
              [] [.imm (BitVec.ofInt 64 (-3)), .var 29] ]
          [.var 86, .var 87]
          [ .bin 41 .xor (.var 27) (.imm 63#64) ]
          [.imm (BitVec.ofInt 64 (-2)), .var 41] ]
      [.var 88, .var 89]
      [] [.imm (BitVec.ofInt 64 (-1)), .imm 0#64] ]

/-- Exact `NobleMemSem.MemProgram` representation of `onixos_rescue_guard`
    (`kernels/fleet/onixos_rescue_guard.nssa`).
    Positional args: `0 = %req`, `1 = %audit`, `2 = %req_len`, `3 = %flags`. -/
def onixosRescueGuardMemProg : MemProgram where
  stmts := [
    .bin 5 .eq (.var 2) (.imm 64#64),
    .iteMulti [100, 101, 102, 103] (.var 5)
      onixosRescueGuardBodyStmts
      [.var 90, .var 91, .var 13, .var 10]
      []
      [.imm (BitVec.ofInt 64 (-1)), .imm 0#64, .imm 0#64, .imm 0#64],
    .bufStore (.var 1) (.imm 0#64) (.var 100),
    .bufStore (.var 1) (.imm 1#64) (.var 101),
    .bufStore (.var 1) (.imm 2#64) (.var 102),
    .bufStore (.var 1) (.imm 3#64) (.var 103)
  ]
  ret := .var 100

private theorem eval_onixosRescueGuardBody (env : MemEnv) (mem0 : Mem)
    (req flags : BitVec 64)
    (hReq : lookupMemEnv env 0 = req)
    (hFlags : lookupMemEnv env 3 = flags) :
    let inp := rescueGuardInputOfMem mem0 req 64#64 flags
    let fin := evalMemStmts { env := env, mem := mem0 } onixosRescueGuardBodyStmts
    lookupMemEnv fin.env 90 = BitVec.ofInt 64 (evalRescueGuard inp) ∧
    fin.mem = mem0 := by
  dsimp only [onixosRescueGuardBodyStmts, emitUle, List.cons_append, List.nil_append,
    evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv, evalMemBinOp,
    evalOperands, condVals, bindMany]
  simp only [hReq, hFlags, condMem_same, bv64_sle_xor_signBit, cond_one_zero_and,
    cond_one_zero_or, cond_one_zero_ne_zero]
  refine ⟨?_, trivial⟩
  let inp := rescueGuardInputOfMem mem0 req 64#64 flags
  have h0 : (0#64 <<< 3#64 : BitVec 64) = 0#64 := rfl
  have h1 : (1#64 <<< 3#64 : BitVec 64) = 8#64 := rfl
  have h2 : (2#64 <<< 3#64 : BitVec 64) = 16#64 := rfl
  have h3 : (3#64 <<< 3#64 : BitVec 64) = 24#64 := rfl
  have h4 : (4#64 <<< 3#64 : BitVec 64) = 32#64 := rfl
  have h5 : (5#64 <<< 3#64 : BitVec 64) = 40#64 := rfl
  have h6 : (6#64 <<< 3#64 : BitVec 64) = 48#64 := rfl
  have h7 : (7#64 <<< 3#64 : BitVec 64) = 56#64 := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6, h7]
  change _ = BitVec.ofInt 64 (evalRescueGuard inp)
  unfold evalRescueGuard
  have hLen64 : ¬ (inp.req_len ≠ 64) := by simp [inp, rescueGuardInputOfMem]
  simp only [hLen64, ↓reduceIte]
  have hK1 : BitVec.ule 1#64 (readU64 mem0 (req + 0#64)) = decide (1 ≤ inp.mutation_kind) :=
    bv_ule_uint64_iff 1 inp.mutation_kind
  have hK4 : BitVec.ule (readU64 mem0 (req + 0#64)) 4#64 = decide (inp.mutation_kind ≤ 4) :=
    bv_ule_uint64_iff inp.mutation_kind 4
  have hAllow : ((readU64 mem0 (req + 8#64) &&& 63#64) == 63#64) =
      decide ((inp.protected_allowlist_mask &&& 0x3F) = 0x3F) :=
    bv_eq_uint64_iff (inp.protected_allowlist_mask &&& 0x3F) 0x3F
  have hOv : ((readU64 mem0 (req + 16#64) &&& readU64 mem0 (req + 8#64)) == 0#64) =
      decide ((inp.target_disable_mask &&& inp.protected_allowlist_mask) = 0) :=
    bv_eq_uint64_iff (inp.target_disable_mask &&& inp.protected_allowlist_mask) 0
  have hCh : BitVec.ule 2#64 (readU64 mem0 (req + 24#64)) = decide (2 ≤ inp.remaining_rescue_channels) :=
    bv_ule_uint64_iff 2 inp.remaining_rescue_channels
  have hGc : (readU64 mem0 (req + 32#64) == 0#64) = decide (inp.gc_targets_blessed_or_current = 0) :=
    bv_eq_uint64_iff inp.gc_targets_blessed_or_current 0
  have hK3 : (readU64 mem0 (req + 0#64) == 3#64) = decide (inp.mutation_kind = 3) :=
    bv_eq_uint64_iff inp.mutation_kind 3
  have hWd : (readU64 mem0 (req + 40#64) == 1#64) = decide (inp.has_boot_bless_watchdog = 1) :=
    bv_eq_uint64_iff inp.has_boot_bless_watchdog 1
  have hQ : (readU64 mem0 (req + 48#64) == 1#64) = decide (inp.iphone_se_quorum_preserved = 1) :=
    bv_eq_uint64_iff inp.iphone_se_quorum_preserved 1
  have hRsv : ((readU64 mem0 (req + 56#64) ||| flags) == 0#64) =
      decide ((inp.reserved_zero ||| inp.flags) = 0) :=
    bv_eq_uint64_iff (inp.reserved_zero ||| inp.flags) 0
  rw [hK1, hK4, hAllow, hOv, hCh, hGc, hK3, hWd, hQ, hRsv]
  by_cases cKind : 1 ≤ inp.mutation_kind ∧ inp.mutation_kind ≤ 4
  · simp only [cKind.1, cKind.2, and_self, not_true_eq_false, decide_true, Bool.and_true,
      Bool.cond_true, ↓reduceIte]
    by_cases cAllow : (inp.protected_allowlist_mask &&& 0x3F) = 0x3F
    · simp only [cAllow, ne_eq, not_true_eq_false, decide_true, Bool.cond_true, ↓reduceIte]
      by_cases cOv : (inp.target_disable_mask &&& inp.protected_allowlist_mask) = 0
      · simp only [cOv, not_true_eq_false, decide_true, Bool.cond_true, ↓reduceIte]
        by_cases cCh : 2 ≤ inp.remaining_rescue_channels
        · simp only [cCh, not_true_eq_false, decide_true, Bool.cond_true, ↓reduceIte]
          by_cases cGc : inp.gc_targets_blessed_or_current = 0
          · simp only [cGc, not_true_eq_false, decide_true, Bool.cond_true, ↓reduceIte]
            by_cases cWd : inp.mutation_kind = 3 ∨ inp.has_boot_bless_watchdog = 1
            · have hNotWd : ¬ (inp.mutation_kind ≠ 3 ∧ inp.has_boot_bless_watchdog ≠ 1) := by
                intro h; rcases cWd with h1 | h2
                · exact h.1 h1
                · exact h.2 h2
              have hOrTrue : (decide (inp.mutation_kind = 3) || decide (inp.has_boot_bless_watchdog = 1)) = true := by
                rcases cWd with h1 | h2 <;> simp [h1, h2]
              simp only [hOrTrue, hNotWd, Bool.cond_true, ↓reduceIte]
              by_cases cQ : inp.iphone_se_quorum_preserved = 1
              · simp only [cQ, not_true_eq_false, decide_true, Bool.cond_true, ↓reduceIte]
                by_cases cRsv : (inp.reserved_zero ||| inp.flags) = 0
                · simp [cRsv]
                · simp [cRsv]
              · simp [cQ]
            · have hNe3 : inp.mutation_kind ≠ 3 := fun h => cWd (Or.inl h)
              have hNe1 : inp.has_boot_bless_watchdog ≠ 1 := fun h => cWd (Or.inr h)
              simp [hNe3, hNe1]
          · simp [cGc]
        · simp [cCh]
      · simp [cOv]
    · simp [cAllow]
  · have hAndFalse : (decide (1 ≤ inp.mutation_kind) && decide (inp.mutation_kind ≤ 4)) = false := by
      by_cases h1 : 1 ≤ inp.mutation_kind
      · have h2 : ¬ (inp.mutation_kind ≤ 4) := fun h2 => cKind ⟨h1, h2⟩
        simp [h1, h2]
      · simp [h1]
    simp [cKind, hAndFalse]

/-- **Universal `NobleMemSem` Refinement for `kernels/fleet/onixos_rescue_guard.nssa`**:
    For EVERY 4-tuple of 64-bit ABI arguments `(req, audit, reqLen, flags)` and EVERY arbitrary
    initial memory `mem0`, evaluating `onixosRescueGuardMemProg` under `NobleMemSem.evalMemProgram`
    returns the EXACT `BitVec.ofInt 64 (evalRescueGuard (rescueGuardInputOfMem mem0 req reqLen flags))`
    and preserves ALL caller memory outside the 32-byte audit buffer `[audit, audit + 32)`. -/
theorem onixos_rescue_guard_nssa_refines_model
    (req audit reqLen flags : BitVec 64) (mem0 : Mem) :
    let inp := rescueGuardInputOfMem mem0 req reqLen flags
    let res := evalMemProgram onixosRescueGuardMemProg [req, audit, reqLen, flags] mem0
    res.retVal = BitVec.ofInt 64 (evalRescueGuard inp) ∧
    memFramePreserved mem0 res.mem [(audit, 32#64)] := by
  dsimp only [evalMemProgram, onixosRescueGuardMemProg, evalMemStmts, evalMemStmt,
    initMemEnv, initMemEnvAux, evalMemOperand, lookupMemEnv, evalMemBinOp, evalOperands,
    condVals, bindMany]
  have hBody := eval_onixosRescueGuardBody
    [(5, cond (reqLen == 64#64) 1#64 0#64), (0, req), (1, audit), (2, reqLen), (3, flags)]
    mem0 req flags rfl rfl
  rcases hBody with ⟨hBodyRet, hBodyMem⟩
  rw [hBodyRet, hBodyMem]
  simp only [cond_one_zero_ne_zero, condMem_same]
  have hLenEq : (reqLen == 64#64) = decide (reqLen.toInt = 64) :=
    bv64_beq_iff_toInt_small (n := 64) (by decide)
  rw [hLenEq]
  have h0 : (0#64 <<< 3#64 : BitVec 64) = 0#64 := rfl
  have h1 : (1#64 <<< 3#64 : BitVec 64) = 8#64 := rfl
  have h2 : (2#64 <<< 3#64 : BitVec 64) = 16#64 := rfl
  have h3 : (3#64 <<< 3#64 : BitVec 64) = 24#64 := rfl
  simp only [h0, h1, h2, h3]
  refine ⟨?_, audit4_stores_preserve_frame mem0 audit _ _ _ _⟩
  by_cases h64 : reqLen.toInt = 64
  · simp only [h64, decide_true, Bool.cond_true]
    have hReqLenEq : reqLen = 64#64 := (bv64_toInt_eq_small (n := 64) (by decide)).mp h64
    subst hReqLenEq
    rfl
  · simp only [h64, decide_false, Bool.cond_false]
    unfold evalRescueGuard rescueGuardInputOfMem
    simp [h64]

private theorem evalRescueGuard_ofInt_eq_zero_imp (inp : RescueGuardInput)
    (hEq : BitVec.ofInt 64 (evalRescueGuard inp) = 0#64) :
    evalRescueGuard inp = 0 := by
  unfold evalRescueGuard at hEq ⊢
  split at hEq
  · exact absurd hEq (by decide)
  · rename_i h1; simp only [h1, ↓reduceIte]
    split at hEq
    · exact absurd hEq (by decide)
    · rename_i h2; simp only [h2, ↓reduceIte]
      split at hEq
      · exact absurd hEq (by decide)
      · rename_i h3; simp only [h3, ↓reduceIte]
        split at hEq
        · exact absurd hEq (by decide)
        · rename_i h4; simp only [h4, ↓reduceIte]
          split at hEq
          · exact absurd hEq (by decide)
          · rename_i h5; simp only [h5, ↓reduceIte]
            split at hEq
            · exact absurd hEq (by decide)
            · rename_i h6; simp only [h6, ↓reduceIte]
              split at hEq
              · exact absurd hEq (by decide)
              · rename_i h7; simp only [h7, ↓reduceIte]
                split at hEq
                · exact absurd hEq (by decide)
                · rename_i h8; simp only [h8, ↓reduceIte]
                  split at hEq
                  · exact absurd hEq (by decide)
                  · rename_i h9; simp only [h9, ↓reduceIte]

/-- Anti-Lockout Law 1 proved directly over `NobleMemSem.evalMemProgram onixosRescueGuardMemProg`. -/
theorem onixos_rescue_guard_nssa_admitted_preserves_allowlist
    (req audit reqLen flags : BitVec 64) (mem0 : Mem)
    (hAdmit : (evalMemProgram onixosRescueGuardMemProg [req, audit, reqLen, flags] mem0).retVal = 0#64) :
    let inp := rescueGuardInputOfMem mem0 req reqLen flags
    (inp.protected_allowlist_mask &&& 0x3F) = 0x3F ∧
    (inp.target_disable_mask &&& inp.protected_allowlist_mask) = 0 := by
  have hRef := (onixos_rescue_guard_nssa_refines_model req audit reqLen flags mem0).1
  rw [hAdmit] at hRef
  exact rescue_guard_admitted_preserves_allowlist _ (evalRescueGuard_ofInt_eq_zero_imp _ hRef.symm)

/-- Anti-Lockout Law 2 proved directly over `NobleMemSem.evalMemProgram onixosRescueGuardMemProg`. -/
theorem onixos_rescue_guard_nssa_admitted_preserves_two_channels
    (req audit reqLen flags : BitVec 64) (mem0 : Mem)
    (hAdmit : (evalMemProgram onixosRescueGuardMemProg [req, audit, reqLen, flags] mem0).retVal = 0#64) :
    (rescueGuardInputOfMem mem0 req reqLen flags).remaining_rescue_channels ≥ 2 := by
  have hRef := (onixos_rescue_guard_nssa_refines_model req audit reqLen flags mem0).1
  rw [hAdmit] at hRef
  exact rescue_guard_admitted_preserves_two_channels _ (evalRescueGuard_ofInt_eq_zero_imp _ hRef.symm)

/-- Anti-Lockout Law 3a proved directly over `NobleMemSem.evalMemProgram onixosRescueGuardMemProg`. -/
theorem onixos_rescue_guard_nssa_admitted_forbids_gc_blessed
    (req audit reqLen flags : BitVec 64) (mem0 : Mem)
    (hAdmit : (evalMemProgram onixosRescueGuardMemProg [req, audit, reqLen, flags] mem0).retVal = 0#64) :
    (rescueGuardInputOfMem mem0 req reqLen flags).gc_targets_blessed_or_current = 0 := by
  have hRef := (onixos_rescue_guard_nssa_refines_model req audit reqLen flags mem0).1
  rw [hAdmit] at hRef
  exact rescue_guard_admitted_forbids_gc_blessed _ (evalRescueGuard_ofInt_eq_zero_imp _ hRef.symm)

/-- Anti-Lockout Law 3b proved directly over `NobleMemSem.evalMemProgram onixosRescueGuardMemProg`. -/
theorem onixos_rescue_guard_nssa_non_gc_requires_watchdog
    (req audit reqLen flags : BitVec 64) (mem0 : Mem)
    (hAdmit : (evalMemProgram onixosRescueGuardMemProg [req, audit, reqLen, flags] mem0).retVal = 0#64)
    (hNotGc : (rescueGuardInputOfMem mem0 req reqLen flags).mutation_kind ≠ 3) :
    (rescueGuardInputOfMem mem0 req reqLen flags).has_boot_bless_watchdog = 1 := by
  have hRef := (onixos_rescue_guard_nssa_refines_model req audit reqLen flags mem0).1
  rw [hAdmit] at hRef
  exact rescue_guard_non_gc_requires_watchdog _ (evalRescueGuard_ofInt_eq_zero_imp _ hRef.symm) hNotGc

/-- Anti-Lockout Law 4a proved directly over `NobleMemSem.evalMemProgram onixosRescueGuardMemProg`. -/
theorem onixos_rescue_guard_nssa_preserves_iphone_se_quorum
    (req audit reqLen flags : BitVec 64) (mem0 : Mem)
    (hAdmit : (evalMemProgram onixosRescueGuardMemProg [req, audit, reqLen, flags] mem0).retVal = 0#64) :
    (rescueGuardInputOfMem mem0 req reqLen flags).iphone_se_quorum_preserved = 1 := by
  have hRef := (onixos_rescue_guard_nssa_refines_model req audit reqLen flags mem0).1
  rw [hAdmit] at hRef
  exact rescue_guard_preserves_iphone_se_quorum _ (evalRescueGuard_ofInt_eq_zero_imp _ hRef.symm)

/-- Anti-Lockout Law 4b + framing proved directly over `NobleMemSem.evalMemProgram onixosRescueGuardMemProg`. -/
theorem onixos_rescue_guard_nssa_admitted_framing
    (req audit reqLen flags : BitVec 64) (mem0 : Mem)
    (hAdmit : (evalMemProgram onixosRescueGuardMemProg [req, audit, reqLen, flags] mem0).retVal = 0#64) :
    let inp := rescueGuardInputOfMem mem0 req reqLen flags
    inp.req_len = 64 ∧ 1 ≤ inp.mutation_kind ∧ inp.mutation_kind ≤ 4 ∧
    (inp.reserved_zero ||| inp.flags) = 0 := by
  have hRef := (onixos_rescue_guard_nssa_refines_model req audit reqLen flags mem0).1
  rw [hAdmit] at hRef
  exact rescue_guard_admitted_framing _ (evalRescueGuard_ofInt_eq_zero_imp _ hRef.symm)

/-- Read-only request-buffer non-interference for `onixos_rescue_guard.nssa` when disjoint from `%audit`. -/
theorem onixos_rescue_guard_nssa_req_untouched_when_disjoint
    (req audit reqLen flags : BitVec 64) (mem0 : Mem)
    (hwReq : noWrapB (req, 64#64) = true)
    (hwAudit : noWrapB (audit, 32#64) = true)
    (hDisj : rangesDisjointB (req, 64#64) (audit, 32#64) = true) :
    let res := evalMemProgram onixosRescueGuardMemProg [req, audit, reqLen, flags] mem0
    ∀ addr : BitVec 64, inRange addr (req, 64#64) → res.mem addr = mem0 addr :=
  memFramePreserved_disjoint_req_untouched mem0 _ req audit 64#64
    (onixos_rescue_guard_nssa_refines_model req audit reqLen flags mem0).2 hwReq hwAudit hDisj

/-! ============================================================================
    SECTION 6: `kernels/fleet/aspen_quorum_auth.nssa` → `NobleMemSem.MemProgram`
    ============================================================================ -/

/-- Exact `NobleMemSem` encoding of `buf.load.u32 baseOp, offOp` via 4 little-endian byte loads. -/
def emitBufLoadU32 (baseOp offOp : MemOperand)
    (o1 o2 o3 b0 b1 b2 b3 s1 s2 s3 m01 m012 dst : Nat) : List MemStmt :=
  [ .bufLoadU8 b0 baseOp offOp,
    .bin o1 .add offOp (.imm 1#64),
    .bufLoadU8 b1 baseOp (.var o1),
    .bin o2 .add offOp (.imm 2#64),
    .bufLoadU8 b2 baseOp (.var o2),
    .bin o3 .add offOp (.imm 3#64),
    .bufLoadU8 b3 baseOp (.var o3),
    .bin s1 .shl (.var b1) (.imm 8#64),
    .bin s2 .shl (.var b2) (.imm 16#64),
    .bin s3 .shl (.var b3) (.imm 24#64),
    .bin m01 .or (.var b0) (.var s1),
    .bin m012 .or (.var m01) (.var s2),
    .bin dst .or (.var m012) (.var s3) ]

private theorem condVals_false_2 (e : MemEnv) (o1 o2 : MemOperand) (x1 x2 : BitVec 64) :
    condVals false (evalOperands e [o1, o2]) [x1, x2] = [x1, x2] := rfl

private theorem condVals_false_3 (e : MemEnv) (o1 o2 o3 : MemOperand) (x1 x2 x3 : BitVec 64) :
    condVals false (evalOperands e [o1, o2, o3]) [x1, x2, x3] = [x1, x2, x3] := rfl

private theorem condVals_false_4 (e : MemEnv) (o1 o2 o3 o4 : MemOperand) (x1 x2 x3 x4 : BitVec 64) :
    condVals false (evalOperands e [o1, o2, o3, o4]) [x1, x2, x3, x4] = [x1, x2, x3, x4] := rfl

private theorem evalMemStmts_cons (st : MemExecState) (s : MemStmt) (ss : List MemStmt) :
    evalMemStmts st (s :: ss) = evalMemStmts (evalMemStmt st s) ss := rfl

private theorem evalMemStmts_iteMulti4_true_projs
    {st : MemExecState} {v0 v1 v2 v3 : Nat} {condOp : MemOperand}
    {thenStmts : List MemStmt} {t0 t1 t2 t3 : MemOperand}
    {elseStmts : List MemStmt} {e0 e1 e2 e3 : MemOperand}
    (hc : (evalMemOperand st.env condOp != 0#64) = true)
    (h10 : v0.beq 1 = false) (h11 : v1.beq 1 = false)
    (h12 : v2.beq 1 = false) (h13 : v3.beq 1 = false)
    (h00 : v0.beq v0 = true) :
    let fin := evalMemStmts st
      [.iteMulti [v0, v1, v2, v3] condOp thenStmts [t0, t1, t2, t3] elseStmts [e0, e1, e2, e3]]
    let stT := evalMemStmts st thenStmts
    fin.mem = stT.mem ∧
    lookupMemEnv fin.env 1 = lookupMemEnv st.env 1 ∧
    lookupMemEnv fin.env v0 = evalMemOperand stT.env t0 := by
  dsimp only [evalMemStmts, evalMemStmt]
  rw [hc]
  simp only [evalOperands, condVals, Bool.cond_true, condMem_true, bindMany, lookupMemEnv,
    h10, h11, h12, h13, h00]
  exact ⟨trivial, trivial, trivial⟩

private theorem evalMemStmts_iteMulti4_false_projs
    {st : MemExecState} {v0 v1 v2 v3 : Nat} {condOp : MemOperand}
    {thenStmts : List MemStmt} {t0 t1 t2 t3 : MemOperand}
    {elseStmts : List MemStmt} {e0 e1 e2 e3 : MemOperand}
    (hc : (evalMemOperand st.env condOp != 0#64) = false)
    (h10 : v0.beq 1 = false) (h11 : v1.beq 1 = false)
    (h12 : v2.beq 1 = false) (h13 : v3.beq 1 = false)
    (h00 : v0.beq v0 = true) :
    let fin := evalMemStmts st
      [.iteMulti [v0, v1, v2, v3] condOp thenStmts [t0, t1, t2, t3] elseStmts [e0, e1, e2, e3]]
    let stE := evalMemStmts st elseStmts
    fin.mem = stE.mem ∧
    lookupMemEnv fin.env 1 = lookupMemEnv st.env 1 ∧
    lookupMemEnv fin.env v0 = evalMemOperand stE.env e0 := by
  dsimp only [evalMemStmts, evalMemStmt]
  rw [hc]
  simp only [evalOperands, condVals, Bool.cond_false, condMem_false, bindMany, lookupMemEnv,
    h10, h11, h12, h13, h00]
  exact ⟨trivial, trivial, trivial⟩

private theorem readU8Zext64_combine_eq_readU32 (mem : Mem) (p : BitVec 64) :
    ((readU8Zext64 mem p ||| (readU8Zext64 mem (p + 1#64) <<< 8#64)) |||
     (readU8Zext64 mem (p + 2#64) <<< 16#64)) |||
    (readU8Zext64 mem (p + 3#64) <<< 24#64) =
    BitVec.zeroExtend 64 (readU32 mem p) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [readU8Zext64, readU32, BitVec.zeroExtend, BitVec.getLsbD_or,
    BitVec.getLsbD_setWidth]
  by_cases h32 : i < 32
  · by_cases hlt8 : i < 8
    · simp [hi, h32, hlt8, show i < 16 by omega, show i < 24 by omega]
    · by_cases hlt16 : i < 16
      · simp [hi, h32, hlt8, hlt16, show i < 24 by omega]
      · by_cases hlt24 : i < 24
        · have hb1 : (mem (p + 1#64)).toBitVec.getLsbD (i - 8) = false :=
            BitVec.getLsbD_of_ge _ _ (by omega)
          simp [hi, h32, hlt8, hlt16, hlt24, hb1]
        · have hb1 : (mem (p + 1#64)).toBitVec.getLsbD (i - 8) = false :=
            BitVec.getLsbD_of_ge _ _ (by omega)
          have hb2 : (mem (p + 2#64)).toBitVec.getLsbD (i - 16) = false :=
            BitVec.getLsbD_of_ge _ _ (by omega)
          simp [hi, h32, hlt8, hlt16, hlt24, hb1, hb2]
  · have hb0 : (mem p).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have hb1 : (mem (p + 1#64)).toBitVec.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have hb2 : (mem (p + 2#64)).toBitVec.getLsbD (i - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have hb3 : (mem (p + 3#64)).toBitVec.getLsbD (i - 24) = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [h32, hb0, hb1, hb2, hb3]

private theorem readU64_eq_zero_iff_readU32_pair (mem : Mem) (p : BitVec 64) :
    readU64 mem p = 0#64 ↔ readU32 mem p = 0#32 ∧ readU32 mem (p + 4#64) = 0#32 := by
  have hlo : ∀ i : Nat, i < 32 →
      (readU64 mem p).getLsbD i = (readU32 mem p).getLsbD i := by
    intro i hi
    simp only [readU64, readU32, BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
    have hlt64 : i < 64 := by omega
    have hlt32 : i < 32 := hi
    have hlt40 : i < 40 := by omega
    have hlt48 : i < 48 := by omega
    have hlt56 : i < 56 := by omega
    by_cases a : i < 8
    · simp [hlt64, hlt32, a, show i < 16 by omega, show i < 24 by omega, hlt40, hlt48, hlt56]
    · by_cases b : i < 16
      · simp [hlt64, hlt32, a, b, show i < 24 by omega, hlt40, hlt48, hlt56]
      · by_cases c : i < 24
        · have hb1 : (mem (p + 1#64)).toBitVec.getLsbD (i - 8) = false :=
            BitVec.getLsbD_of_ge _ _ (by omega)
          simp [hlt64, hlt32, a, b, c, hb1, hlt40, hlt48, hlt56]
        · have hb1 : (mem (p + 1#64)).toBitVec.getLsbD (i - 8) = false :=
            BitVec.getLsbD_of_ge _ _ (by omega)
          have hb2 : (mem (p + 2#64)).toBitVec.getLsbD (i - 16) = false :=
            BitVec.getLsbD_of_ge _ _ (by omega)
          simp [hlt64, hlt32, a, b, c, hb1, hb2, hlt40, hlt48, hlt56]
  have hhi : ∀ i : Nat, i < 32 →
      (readU64 mem p).getLsbD (i + 32) = (readU32 mem (p + 4#64)).getLsbD i := by
    intro i hi
    have hadd5 : (p + 4#64) + 1#64 = p + 5#64 := by rw [BitVec.add_assoc]; rfl
    have hadd6 : (p + 4#64) + 2#64 = p + 6#64 := by rw [BitVec.add_assoc]; rfl
    have hadd7 : (p + 4#64) + 3#64 = p + 7#64 := by rw [BitVec.add_assoc]; rfl
    simp only [readU64, readU32, BitVec.zeroExtend, hadd5, hadd6, hadd7, BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth]
    have hlt64 : i + 32 < 64 := by omega
    have h32n : ¬ (i + 32 < 32) := by omega
    have hsub32 : i + 32 - 32 = i := by omega
    by_cases a : i < 8
    · simp [hi, hlt64, h32n, hsub32, a,
        show i + 32 < 40 by omega, show i + 32 < 48 by omega, show i + 32 < 56 by omega,
        show i < 16 by omega, show i < 24 by omega]
    · by_cases b : i < 16
      · have hb4 : (mem (p + 4#64)).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
        simp [hi, hlt64, hb4, h32n, hsub32, a, b,
          show ¬ (i + 32 < 40) by omega, show i + 32 < 48 by omega, show i + 32 < 56 by omega,
          show i < 24 by omega, show i + 32 - 40 = i - 8 by omega]
      · by_cases c : i < 24
        · have hb4 : (mem (p + 4#64)).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
          have hb5 : (mem (p + 5#64)).toBitVec.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
          simp [hi, hlt64, hb4, hb5, h32n, hsub32, a, b, c,
            show ¬ (i + 32 < 40) by omega, show ¬ (i + 32 < 48) by omega, show i + 32 < 56 by omega,
            show i + 32 - 40 = i - 8 by omega, show i + 32 - 48 = i - 16 by omega]
        · have hb4 : (mem (p + 4#64)).toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
          have hb5 : (mem (p + 5#64)).toBitVec.getLsbD (i - 8) = false := BitVec.getLsbD_of_ge _ _ (by omega)
          have hb6 : (mem (p + 6#64)).toBitVec.getLsbD (i - 16) = false := BitVec.getLsbD_of_ge _ _ (by omega)
          simp [hi, hlt64, hb4, hb5, hb6, h32n, hsub32, a, b, c,
            show ¬ (i + 32 < 40) by omega, show ¬ (i + 32 < 48) by omega, show ¬ (i + 32 < 56) by omega,
            show i + 32 - 40 = i - 8 by omega, show i + 32 - 48 = i - 16 by omega,
            show i + 32 - 56 = i - 24 by omega]
  constructor
  · intro h64
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [← hlo i hi, h64]; simp
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [← hhi i hi, h64]; simp
  · rintro ⟨h0, h1⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases h32 : i < 32
    · rw [hlo i h32, h0]; simp
    · have hj : i - 32 < 32 := by omega
      have heq : (i - 32) + 32 = i := by omega
      rw [← heq, hhi (i - 32) hj, h1]; simp

private theorem ofInt64_eq_zero_iff_small {d : Int} (hlo : -20 ≤ d) (hhi : d ≤ 0) :
    (BitVec.ofInt 64 d == 0#64) = decide (d = 0) := by
  by_cases h0 : d = 0
  · subst h0; rfl
  · rw [decide_eq_false h0]
    cases hb : (BitVec.ofInt 64 d == 0#64)
    · rfl
    · exfalso
      have heq : BitVec.ofInt 64 d = 0#64 := eq_of_beq hb
      have hint := congrArg BitVec.toInt heq
      rw [BitVec.toInt_ofInt] at hint
      have hbmod : Int.bmod d (2 ^ 64) = d := by
        rw [Int.bmod_eq_of_le (by omega) (by omega)]
      rw [hbmod] at hint
      exact h0 hint

private theorem ofInt64_ne_zero_of_neg_small {d : Int} (hlo : -20 ≤ d) (hneg : d < 0) :
    BitVec.ofInt 64 d ≠ 0#64 := by
  intro heq
  have h := ofInt64_eq_zero_iff_small hlo (by omega)
  have hne : d ≠ 0 := by omega
  rw [heq, decide_eq_false hne] at h
  exact Bool.noConfusion h

private theorem bv64_slt_ofNat_small {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.slt_eq_decide]
  have h1 : (BitVec.ofNat 64 a).toInt = Int.ofNat a := by
    simp only [BitVec.toInt, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    have hlt : 2 * a < 2 ^ 64 := by omega
    simp [hlt]
  have h2 : (BitVec.ofNat 64 b).toInt = Int.ofNat b := by
    simp only [BitVec.toInt, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    have hlt : 2 * b < 2 ^ 64 := by omega
    simp [hlt]
  rw [h1, h2]
  by_cases h : a < b <;> simp [h]

private theorem bv_zeroExtend64_eq_uint32 (x y : UInt32) :
    (BitVec.zeroExtend 64 x.toBitVec == BitVec.zeroExtend 64 y.toBitVec) = decide (x = y) := by
  by_cases h : x = y
  · subst h; simp
  · rw [decide_eq_false h]
    cases hb : (BitVec.zeroExtend 64 x.toBitVec == BitVec.zeroExtend 64 y.toBitVec)
    · rfl
    · exfalso
      have heq := congrArg BitVec.toNat (eq_of_beq hb)
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at heq
      have hx : x.toBitVec.toNat < 2 ^ 32 := x.toBitVec.isLt
      have hy : y.toBitVec.toNat < 2 ^ 32 := y.toBitVec.isLt
      have hmodx : x.toBitVec.toNat % 2 ^ 64 = x.toBitVec.toNat := Nat.mod_eq_of_lt (by omega)
      have hmody : y.toBitVec.toNat % 2 ^ 64 = y.toBitVec.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hmodx, hmody] at heq
      exact h (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))

private theorem bv_ule_zeroExtend64_uint32 (x y : UInt32) :
    BitVec.ule (BitVec.zeroExtend 64 x.toBitVec) (BitVec.zeroExtend 64 y.toBitVec) = decide (x ≤ y) := by
  simp only [BitVec.ule, BitVec.zeroExtend, BitVec.toNat_setWidth, UInt32.le_iff_toNat_le, UInt32.toNat]
  have hx : x.toBitVec.toNat < 2 ^ 32 := x.toBitVec.isLt
  have hy : y.toBitVec.toNat < 2 ^ 32 := y.toBitVec.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem uint32_toUInt64_toBitVec (x : UInt32) :
    x.toUInt64.toBitVec = BitVec.zeroExtend 64 x.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have h1 : x.toUInt64.toBitVec.toNat = x.toNat := UInt32.toNat_toUInt64 x
  have h2 : (BitVec.zeroExtend 64 x.toBitVec).toNat = x.toNat := by
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, UInt32.toNat]
    have hx : x.toBitVec.toNat < 2 ^ 32 := x.toBitVec.isLt
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2]

private theorem bv64_shl_mask63_eq_uint64_shl (a b : UInt64) :
    a.toBitVec <<< (b.toBitVec &&& 63#64) = (a <<< b).toBitVec := by
  rw [UInt64.toBitVec_shiftLeft]
  have hArg : (b.toBitVec &&& 63#64) = (b.toBitVec % 64) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_umod, BitVec.toNat_ofNat]
    have h := Nat.and_two_pow_sub_one_eq_mod b.toBitVec.toNat 6
    simpa using h
  rw [hArg]

private theorem bv64_popcount4_eq (m : UInt64) :
    ((m.toBitVec &&& 1#64) + ((m.toBitVec >>> 1#64) &&& 1#64)) +
    (((m.toBitVec >>> 2#64) &&& 1#64) + ((m.toBitVec >>> 3#64) &&& 1#64)) =
    BitVec.ofNat 64 (popcount4 m) := by
  have hb0 : (m.toBitVec &&& 1#64).toNat = (m &&& 1).toNat := rfl
  have hb1 : ((m.toBitVec >>> 1#64) &&& 1#64).toNat = ((m >>> 1) &&& 1).toNat := rfl
  have hb2 : ((m.toBitVec >>> 2#64) &&& 1#64).toNat = ((m >>> 2) &&& 1).toNat := rfl
  have hb3 : ((m.toBitVec >>> 3#64) &&& 1#64).toNat = ((m >>> 3) &&& 1).toNat := rfl
  have le0 : (m &&& 1).toNat ≤ 1 := by
    change (m.toBitVec &&& 1#64).toNat ≤ 1
    rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
  have le1 : ((m >>> 1) &&& 1).toNat ≤ 1 := by
    change ((m >>> 1).toBitVec &&& 1#64).toNat ≤ 1
    rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
  have le2 : ((m >>> 2) &&& 1).toNat ≤ 1 := by
    change ((m >>> 2).toBitVec &&& 1#64).toNat ≤ 1
    rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
  have le3 : ((m >>> 3) &&& 1).toNat ≤ 1 := by
    change ((m >>> 3).toBitVec &&& 1#64).toNat ≤ 1
    rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
  apply BitVec.eq_of_toNat_eq
  unfold popcount4
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hb0, hb1, hb2, hb3]
  omega

private theorem popcount4_le4 (m : UInt64) : popcount4 m ≤ 4 := by
  unfold popcount4
  have le0 : (m &&& 1).toNat ≤ 1 := by
    change (m.toBitVec &&& 1#64).toNat ≤ 1
    rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
  have le1 : ((m >>> 1) &&& 1).toNat ≤ 1 := by
    change ((m >>> 1).toBitVec &&& 1#64).toNat ≤ 1
    rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
  have le2 : ((m >>> 2) &&& 1).toNat ≤ 1 := by
    change ((m >>> 2).toBitVec &&& 1#64).toNat ≤ 1
    rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
  have le3 : ((m >>> 3) &&& 1).toNat ≤ 1 := by
    change ((m >>> 3).toBitVec &&& 1#64).toNat ≤ 1
    rw [BitVec.toNat_and]; exact Nat.le_trans Nat.and_le_right (by decide)
  omega

/-- Extract a single 8-byte signature slot from `mem0` at `req + off`. -/
def sigSlotOfMem (mem0 : Mem) (req off : BitVec 64) : SigSlot where
  shard_id := UInt32.ofBitVec (readU32 mem0 (req + off))
  sig_verified := UInt32.ofBitVec (readU32 mem0 (req + (off + 4#64)))

/-- Extract the exact `QuorumInput` attestation bundle from byte-addressed memory `mem0` at
    `[req, req + 128)` plus scalar length `reqLen`. -/
def quorumInputOfMem (mem0 : Mem) (req reqLen : BitVec 64) : QuorumInput where
  req_len := reqLen.toInt
  action_tier := UInt64.ofBitVec (readU64 mem0 (req + 0#64))
  now := UInt64.ofBitVec (readU64 mem0 (req + 8#64))
  expires_at := UInt64.ofBitVec (readU64 mem0 (req + 16#64))
  requested_ttl := UInt64.ofBitVec (readU64 mem0 (req + 24#64))
  approved_ttl := UInt64.ofBitVec (readU64 mem0 (req + 32#64))
  max_ttl := UInt64.ofBitVec (readU64 mem0 (req + 40#64))
  nonce_seq := UInt64.ofBitVec (readU64 mem0 (req + 48#64))
  last_seen_nonce := UInt64.ofBitVec (readU64 mem0 (req + 56#64))
  expected_host := UInt64.ofBitVec (readU64 mem0 (req + 64#64))
  signed_host := UInt64.ofBitVec (readU64 mem0 (req + 72#64))
  sig_count := UInt64.ofBitVec (readU64 mem0 (req + 80#64))
  slot0 := sigSlotOfMem mem0 req 88#64
  slot1 := sigSlotOfMem mem0 req 96#64
  slot2 := sigSlotOfMem mem0 req 104#64
  slot3 := sigSlotOfMem mem0 req 112#64
  reserved_zero := UInt64.ofBitVec (readU64 mem0 (req + 120#64))

/-- Header loads of `kernels/fleet/aspen_quorum_auth.nssa` (lines 79-90). -/
def quorumLoadHeaderStmts : List MemStmt :=
  [ .bufLoad 10 (.var 0) (.imm 0#64),
    .bufLoad 11 (.var 0) (.imm 1#64),
    .bufLoad 12 (.var 0) (.imm 2#64),
    .bufLoad 13 (.var 0) (.imm 3#64),
    .bufLoad 14 (.var 0) (.imm 4#64),
    .bufLoad 15 (.var 0) (.imm 5#64),
    .bufLoad 16 (.var 0) (.imm 6#64),
    .bufLoad 17 (.var 0) (.imm 7#64),
    .bufLoad 18 (.var 0) (.imm 8#64),
    .bufLoad 19 (.var 0) (.imm 9#64),
    .bufLoad 20 (.var 0) (.imm 10#64),
    .bufLoad 21 (.var 0) (.imm 15#64) ]

/-- Step 2 of `kernels/fleet/aspen_quorum_auth.nssa` (lines 92-97): `action_tier <=u 2 -> dec2 (33)`. -/
def quorumStep2Stmts : List MemStmt :=
  emitUle 30 31 32 (.var 10) (.imm 2#64) ++
  [ .ite 33 (.var 32) [] (.imm 0#64) [] (.imm (BitVec.ofInt 64 (-2))) ]

/-- Step 3 of `kernels/fleet/aspen_quorum_auth.nssa` (lines 99-115): expiry & TTL window -> `dec3 (35), rem_ttl (36)`. -/
def quorumStep3Stmts : List MemStmt :=
  [ .bin 34 .eq (.var 33) (.imm 0#64),
    .iteMulti [35, 36] (.var 34)
      (emitUlt 37 38 39 (.var 11) (.var 12) ++
        [ .iteMulti [40, 41] (.var 39)
            ([ .bin 42 .sub (.var 12) (.var 11) ] ++
              emitUle 43 44 45 (.var 42) (.var 15) ++
              [ .ite 46 (.var 45) [] (.imm 0#64) [] (.imm (BitVec.ofInt 64 (-3))) ])
            [.var 46, .var 42]
            [] [.imm (BitVec.ofInt 64 (-3)), .imm 0#64] ])
      [.var 40, .var 41]
      [] [.var 33, .imm 0#64] ]

/-- Step 4 of `kernels/fleet/aspen_quorum_auth.nssa` (lines 117-135): TTL non-escalation -> `dec4 (51)`. -/
def quorumStep4Stmts : List MemStmt :=
  [ .bin 50 .eq (.var 35) (.imm 0#64),
    .ite 51 (.var 50)
      (emitUle 52 53 54 (.imm 1#64) (.var 14) ++
        emitUle 55 56 57 (.var 14) (.var 13) ++
        emitUle 58 59 60 (.var 14) (.var 36) ++
        emitUle 61 62 63 (.var 13) (.var 15) ++
        emitUle 64 65 66 (.var 15) (.imm 86400#64) ++
        [ .bin 67 .and (.var 54) (.var 57),
          .bin 68 .and (.var 67) (.var 60),
          .bin 69 .and (.var 68) (.var 63),
          .bin 70 .and (.var 69) (.var 66),
          .ite 71 (.var 70) [] (.imm 0#64) [] (.imm (BitVec.ofInt 64 (-4))) ])
      (.var 71)
      [] (.var 35) ]

/-- Step 5 of `kernels/fleet/aspen_quorum_auth.nssa` (lines 137-146): monotonic anti-replay nonce -> `dec5 (76)`. -/
def quorumStep5Stmts : List MemStmt :=
  [ .bin 75 .eq (.var 51) (.imm 0#64),
    .ite 76 (.var 75)
      (emitUlt 77 78 79 (.var 17) (.var 16) ++
        [ .ite 80 (.var 79) [] (.imm 0#64) [] (.imm (BitVec.ofInt 64 (-5))) ])
      (.var 80)
      [] (.var 51) ]

/-- Step 6 of `kernels/fleet/aspen_quorum_auth.nssa` (lines 148-159): host tag binding -> `dec6 (82)`. -/
def quorumStep6Stmts : List MemStmt :=
  [ .bin 81 .eq (.var 76) (.imm 0#64),
    .ite 82 (.var 81)
      [ .bin 83 .eq (.var 19) (.var 18),
        .bin 84 .ne (.var 18) (.imm 0#64),
        .bin 85 .and (.var 83) (.var 84),
        .ite 86 (.var 85) [] (.imm 0#64) [] (.imm (BitVec.ofInt 64 (-6))) ]
      (.var 86)
      [] (.var 76) ]

/-- Step 7 of `kernels/fleet/aspen_quorum_auth.nssa` (lines 161-172): signature count bounds -> `dec7 (88)`. -/
def quorumStep7Stmts : List MemStmt :=
  [ .bin 87 .eq (.var 82) (.imm 0#64),
    .ite 88 (.var 87)
      (emitUle 89 90 91 (.imm 1#64) (.var 20) ++
        emitUle 92 93 94 (.var 20) (.imm 4#64) ++
        [ .bin 95 .and (.var 91) (.var 94),
          .ite 96 (.var 95) [] (.imm 0#64) [] (.imm (BitVec.ofInt 64 (-7))) ])
      (.var 96)
      [] (.var 82) ]

/-- Steps 2..7 of `kernels/fleet/aspen_quorum_auth.nssa` (lines 92-172), composed modularly. -/
def quorumSteps2to7Stmts : List MemStmt :=
  quorumStep2Stmts ++ quorumStep3Stmts ++ quorumStep4Stmts ++
  quorumStep5Stmts ++ quorumStep6Stmts ++ quorumStep7Stmts

/-- Step 8 loop body of `kernels/fleet/aspen_quorum_auth.nssa` (lines 177-210).
    Loop var `110 = %i`, accumulators `111 = %decision`, `112 = %mask`, yields `[160, 161]`. -/
def quorumStep8LoopBody : List MemStmt :=
  [ .bin 113 .eq (.var 111) (.imm 0#64),
    .iteMulti [160, 161] (.var 113)
      ([ .bin 114 .shl (.var 110) (.imm 3#64),
         .bin 115 .add (.imm 88#64) (.var 114),
         .bin 116 .and (.var 115) (.imm 127#64),
         .bin 117 .add (.var 116) (.imm 4#64),
         .bin 118 .and (.var 117) (.imm 127#64) ] ++
        emitBufLoadU32 (.var 0) (.var 116) 119 120 121 122 123 124 125 126 127 128 129 130 131 ++
        emitBufLoadU32 (.var 0) (.var 118) 132 133 134 135 136 137 138 139 140 141 142 143 144 ++
        [ .bin 145 .eq (.var 144) (.imm 1#64),
          .iteMulti [158, 159] (.var 145)
            (emitUle 146 147 148 (.var 131) (.imm 3#64) ++
              [ .iteMulti [156, 157] (.var 148)
                  [ .bin 149 .shl (.imm 1#64) (.var 131),
                    .bin 150 .and (.var 112) (.var 149),
                    .bin 151 .eq (.var 150) (.imm 0#64),
                    .iteMulti [154, 155] (.var 151)
                      [ .bin 152 .or (.var 112) (.var 149) ]
                      [.imm 0#64, .var 152]
                      [] [.imm (BitVec.ofInt 64 (-10)), .var 112] ]
                  [.var 154, .var 155]
                  [] [.imm (BitVec.ofInt 64 (-9)), .var 112] ])
            [.var 156, .var 157]
            [] [.imm (BitVec.ofInt 64 (-8)), .var 112] ])
      [.var 158, .var 159]
      [] [.var 111, .var 112] ]

/-- Step 8 of `kernels/fleet/aspen_quorum_auth.nssa` (lines 175-225):
    bounded loop over `0..sig_count` + 4-bit popcount -> `101 = dec8`, `102 = mask8`, `103 = distinct_count`. -/
def quorumStep8Stmts : List MemStmt :=
  [ .bin 100 .eq (.var 88) (.imm 0#64),
    .iteMulti [101, 102, 103] (.var 100)
      [ .forLoop 110 (.var 20) [(111, .imm 0#64), (112, .imm 0#64)]
          quorumStep8LoopBody [.var 160, .var 161] [170, 171] 4,
        .bin 172 .and (.var 171) (.imm 1#64),
        .bin 173 .shr (.var 171) (.imm 1#64),
        .bin 174 .and (.var 173) (.imm 1#64),
        .bin 175 .shr (.var 171) (.imm 2#64),
        .bin 176 .and (.var 175) (.imm 1#64),
        .bin 177 .shr (.var 171) (.imm 3#64),
        .bin 178 .and (.var 177) (.imm 1#64),
        .bin 179 .add (.var 172) (.var 174),
        .bin 180 .add (.var 176) (.var 178),
        .bin 181 .add (.var 179) (.var 180) ]
      [.var 170, .var 171, .var 181]
      [] [.var 88, .imm 0#64, .imm 0#64] ]

/-- Step 9 of `kernels/fleet/aspen_quorum_auth.nssa` (lines 228-259):
    action-tier hardware quorum enforcement -> `186 = dec9`. -/
def quorumStep9Stmts : List MemStmt :=
  [ .bin 185 .eq (.var 101) (.imm 0#64),
    .ite 186 (.var 185)
      [ .bin 187 .eq (.var 10) (.imm 0#64),
        .ite 188 (.var 187)
          [ .bin 189 .and (.var 102) (.imm 1#64),
            .bin 190 .ne (.var 189) (.imm 0#64),
            .ite 191 (.var 190) [] (.imm 0#64) [] (.imm (BitVec.ofInt 64 (-11))) ]
          (.var 191)
          [ .bin 192 .eq (.var 10) (.imm 1#64),
            .ite 193 (.var 192)
              [ .bin 194 .and (.var 102) (.imm 5#64),
                .bin 195 .ne (.var 194) (.imm 0#64),
                .ite 196 (.var 195) [] (.imm 0#64) [] (.imm (BitVec.ofInt 64 (-12))) ]
              (.var 196)
              (emitUle 197 198 199 (.imm 2#64) (.var 103) ++
                [ .ite 200 (.var 199) [] (.imm 0#64) [] (.imm (BitVec.ofInt 64 (-13))) ])
              (.var 200) ]
          (.var 193) ]
      (.var 188)
      [] (.var 101) ]

/-- Step 10 loop body of `kernels/fleet/aspen_quorum_auth.nssa` (lines 266-276):
    checks every trailing unused slot `u ∈ [sig_count..4)` is all-zero. -/
def quorumStep10LoopBody : List MemStmt :=
  emitUle 212 213 214 (.var 20) (.var 210) ++
  [ .ite 222 (.var 214)
      [ .bin 215 .shl (.var 210) (.imm 3#64),
        .bin 216 .add (.imm 88#64) (.var 215),
        .bin 217 .and (.var 216) (.imm 127#64),
        .bin 218 .shr (.var 217) (.imm 3#64),
        .bufLoad 219 (.var 0) (.var 218),
        .bin 220 .or (.var 211) (.var 219) ]
      (.var 220)
      [] (.var 211) ]

/-- Step 10 of `kernels/fleet/aspen_quorum_auth.nssa` (lines 263-284):
    trailing unused slots and reserved word must be zero, else `-14` -> `206 = dec10`, `207 = audit_ttl`. -/
def quorumStep10Stmts : List MemStmt :=
  [ .bin 205 .eq (.var 186) (.imm 0#64),
    .iteMulti [206, 207] (.var 205)
      [ .forLoop 210 (.imm 4#64) [(211, .var 21)] quorumStep10LoopBody [.var 222] [225] 4,
        .bin 226 .eq (.var 225) (.imm 0#64),
        .iteMulti [227, 228] (.var 226)
          [] [.imm 0#64, .var 14]
          [] [.imm (BitVec.ofInt 64 (-14)), .imm 0#64] ]
      [.var 227, .var 228]
      [] [.var 186, .imm 0#64] ]

/-- Exact `NobleMemSem.MemProgram` representation of `aspen_quorum_auth`
    (`kernels/fleet/aspen_quorum_auth.nssa`).
    Positional args: `0 = %req`, `1 = %audit`, `2 = %req_len`, `3 = %flags`. -/
def aspenQuorumAuthMemProg : MemProgram where
  stmts := [
    .bin 5 .eq (.var 2) (.imm 128#64),
    .iteMulti [240, 241, 242, 243] (.var 5)
      (quorumLoadHeaderStmts ++ quorumSteps2to7Stmts ++ quorumStep8Stmts ++
        quorumStep9Stmts ++ quorumStep10Stmts)
      [.var 206, .var 102, .var 103, .var 207]
      []
      [.imm (BitVec.ofInt 64 (-1)), .imm 0#64, .imm 0#64, .imm 0#64],
    .bufStore (.var 1) (.imm 0#64) (.var 240),
    .bufStore (.var 1) (.imm 1#64) (.var 241),
    .bufStore (.var 1) (.imm 2#64) (.var 242),
    .bufStore (.var 1) (.imm 3#64) (.var 243)
  ]
  ret := .var 240

private theorem eval_quorumStep8_slot (env : MemEnv) (mem0 : Mem)
    (req : BitVec 64) (hReq : lookupMemEnv env 0 = req)
    (idx : Nat) (hIdx : idx < 4)
    (st : Int × UInt64) (hLo : -20 ≤ st.1) (hHi : st.1 ≤ 0) :
    let off : BitVec 64 := 88#64 + (BitVec.ofNat 64 idx <<< 3#64)
    let slot := sigSlotOfMem mem0 req off
    let res := evalLoopBodyStep env 110 [111, 112] quorumStep8LoopBody [.var 160, .var 161]
      (BitVec.ofNat 64 idx) ([BitVec.ofInt 64 st.1, st.2.toBitVec], mem0)
    let next := evalSlotStep st slot
    res = ([BitVec.ofInt 64 next.1, next.2.toBitVec], mem0) ∧ -20 ≤ next.1 ∧ next.1 ≤ 0 := by
  dsimp only [evalLoopBodyStep, quorumStep8LoopBody, emitBufLoadU32, emitUle,
    List.cons_append, List.nil_append, evalMemStmts, evalMemStmt, evalMemOperand,
    lookupMemEnv, evalMemBinOp, evalOperands, condVals, bindMany]
  simp only [hReq, condMem_same, bv64_sle_xor_signBit, cond_one_zero_ne_zero]
  have hMaskOff : ∀ k : Nat, k < 4 →
      ((88#64 + (BitVec.ofNat 64 k <<< (3#64 &&& 63#64))) &&& 127#64) =
      88#64 + (BitVec.ofNat 64 k <<< 3#64) := by
    intro k hk
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl <;> rfl
  have hMaskFlag : ∀ k : Nat, k < 4 →
      (((88#64 + (BitVec.ofNat 64 k <<< 3#64)) + 4#64) &&& 127#64) =
      (88#64 + (BitVec.ofNat 64 k <<< 3#64)) + 4#64 := by
    intro k hk
    have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk4 with rfl | rfl | rfl | rfl <;> rfl
  rw [hMaskOff idx hIdx, hMaskFlag idx hIdx]
  let off : BitVec 64 := 88#64 + (BitVec.ofNat 64 idx <<< 3#64)
  have ha1 : req + (off + 1#64) = (req + off) + 1#64 := (BitVec.add_assoc req off 1#64).symm
  have ha2 : req + (off + 2#64) = (req + off) + 2#64 := (BitVec.add_assoc req off 2#64).symm
  have ha3 : req + (off + 3#64) = (req + off) + 3#64 := (BitVec.add_assoc req off 3#64).symm
  have hb1 : req + (off + 4#64 + 1#64) = (req + (off + 4#64)) + 1#64 :=
    (BitVec.add_assoc req (off + 4#64) 1#64).symm
  have hb2 : req + (off + 4#64 + 2#64) = (req + (off + 4#64)) + 2#64 :=
    (BitVec.add_assoc req (off + 4#64) 2#64).symm
  have hb3 : req + (off + 4#64 + 3#64) = (req + (off + 4#64)) + 3#64 :=
    (BitVec.add_assoc req (off + 4#64) 3#64).symm
  have hs8 : (8#64 &&& 63#64 : BitVec 64) = 8#64 := rfl
  have hs16 : (16#64 &&& 63#64 : BitVec 64) = 16#64 := rfl
  have hs24 : (24#64 &&& 63#64 : BitVec 64) = 24#64 := rfl
  rw [ha1, ha2, ha3, hb1, hb2, hb3, hs8, hs16, hs24,
      readU8Zext64_combine_eq_readU32 mem0 (req + off),
      readU8Zext64_combine_eq_readU32 mem0 (req + (off + 4#64))]
  have hIdBv : BitVec.zeroExtend 64 (readU32 mem0 (req + off)) =
      BitVec.zeroExtend 64 (sigSlotOfMem mem0 req off).shard_id.toBitVec := rfl
  have hVerBv : BitVec.zeroExtend 64 (readU32 mem0 (req + (off + 4#64))) =
      BitVec.zeroExtend 64 (sigSlotOfMem mem0 req off).sig_verified.toBitVec := rfl
  rw [hIdBv, hVerBv]
  have hDec0 : (BitVec.ofInt 64 st.1 == 0#64) = decide (st.1 = 0) :=
    ofInt64_eq_zero_iff_small hLo hHi
  have hVer1 : (BitVec.zeroExtend 64 (sigSlotOfMem mem0 req off).sig_verified.toBitVec == 1#64) =
      decide ((sigSlotOfMem mem0 req off).sig_verified = 1) :=
    bv_zeroExtend64_eq_uint32 (sigSlotOfMem mem0 req off).sig_verified 1
  have hId3 : BitVec.ule (BitVec.zeroExtend 64 (sigSlotOfMem mem0 req off).shard_id.toBitVec) 3#64 =
      decide ((sigSlotOfMem mem0 req off).shard_id ≤ 3) :=
    bv_ule_zeroExtend64_uint32 (sigSlotOfMem mem0 req off).shard_id 3
  have hShl : 1#64 <<< (BitVec.zeroExtend 64 (sigSlotOfMem mem0 req off).shard_id.toBitVec &&& 63#64) =
      ((1 : UInt64) <<< (sigSlotOfMem mem0 req off).shard_id.toUInt64).toBitVec := by
    rw [← uint32_toUInt64_toBitVec (sigSlotOfMem mem0 req off).shard_id]
    exact bv64_shl_mask63_eq_uint64_shl 1 (sigSlotOfMem mem0 req off).shard_id.toUInt64
  rw [hDec0, hVer1, hId3, hShl]
  have hFresh : ((st.2.toBitVec &&& ((1 : UInt64) <<< (sigSlotOfMem mem0 req off).shard_id.toUInt64).toBitVec) == 0#64) =
      decide ((st.2 &&& ((1 : UInt64) <<< (sigSlotOfMem mem0 req off).shard_id.toUInt64)) = 0) :=
    bv_eq_uint64_iff (st.2 &&& ((1 : UInt64) <<< (sigSlotOfMem mem0 req off).shard_id.toUInt64)) 0
  rw [hFresh]
  rcases st with ⟨dec, mask⟩
  dsimp only [evalSlotStep] at hLo hHi ⊢
  generalize sigSlotOfMem mem0 req off = slot
  by_cases cDec : dec = 0
  · simp only [cDec, decide_true, Bool.cond_true, ↓reduceIte]
    by_cases cVer : slot.sig_verified = 1
    · simp only [cVer, decide_true, Bool.cond_true, ↓reduceIte]
      by_cases cId : slot.shard_id ≤ 3
      · simp only [cId, decide_true, Bool.cond_true, ↓reduceIte]
        by_cases cFresh : (mask &&& ((1 : UInt64) <<< slot.shard_id.toUInt64)) = 0
        · simp only [cFresh, decide_true, Bool.cond_true, ↓reduceIte]
          exact ⟨rfl, by omega, by omega⟩
        · simp only [cFresh, decide_false, Bool.cond_false, ↓reduceIte]
          exact ⟨trivial, by omega, by omega⟩
      · simp only [cId, decide_false, Bool.cond_false, ↓reduceIte]
        exact ⟨trivial, by omega, by omega⟩
    · simp only [cVer, decide_false, Bool.cond_false, ↓reduceIte]
      exact ⟨trivial, by omega, by omega⟩
  · simp only [cDec, decide_false, Bool.cond_false, ↓reduceIte]
    exact ⟨trivial, hLo, hHi⟩

private theorem eval_quorumStep8_loop (env : MemEnv) (mem0 : Mem)
    (req reqLen : BitVec 64) (hReq : lookupMemEnv env 0 = req)
    (hScLe4 : (quorumInputOfMem mem0 req reqLen).sig_count ≤ 4) :
    let inp := quorumInputOfMem mem0 req reqLen
    let fin := evalMemForLoop env 110 inp.sig_count.toBitVec [111, 112]
      quorumStep8LoopBody [.var 160, .var 161] 0 [0#64, 0#64] mem0 4
    let slotRes := evalSigSlots inp
    fin = ([BitVec.ofInt 64 slotRes.1, slotRes.2.toBitVec], mem0) ∧
    -20 ≤ slotRes.1 ∧ slotRes.1 ≤ 0 := by
  let inp := quorumInputOfMem mem0 req reqLen
  have hnLe4 : inp.sig_count.toNat ≤ 4 := hScLe4
  have hSlt : ∀ k : Nat, k < 4 →
      BitVec.slt (BitVec.ofNat 64 k) inp.sig_count.toBitVec = decide (k < inp.sig_count.toNat) := by
    intro k hk
    rw [BitVec.slt]
    have hkInt : (BitVec.ofNat 64 k).toInt = (k : Int) := by
      rw [BitVec.toInt, BitVec.toNat_ofNat]
      have hmod : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
      rw [hmod]; split <;> omega
    have hscInt : inp.sig_count.toBitVec.toInt = (inp.sig_count.toNat : Int) := by
      rw [BitVec.toInt]
      have hEqNat : inp.sig_count.toBitVec.toNat = inp.sig_count.toNat := rfl
      rw [hEqNat]
      split <;> omega
    rw [hkInt, hscInt]
    by_cases h : k < inp.sig_count.toNat
    · rw [decide_eq_true (by omega), decide_eq_true h]
    · rw [decide_eq_false (by omega), decide_eq_false h]
  have hStep := fun k hk st hLo hHi => eval_quorumStep8_slot env mem0 req hReq k hk st hLo hHi
  have hEqIter := evalMemForLoop_eq_evalIterFrom env 110 [111, 112] quorumStep8LoopBody
    [.var 160, .var 161] inp.sig_count.toNat 0 4 [0#64, 0#64] mem0 (by omega) (by omega) (by omega)
  have hScBv : BitVec.ofNat 64 inp.sig_count.toNat = inp.sig_count.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, UInt64.toNat]
    exact Nat.mod_eq_of_lt inp.sig_count.toBitVec.isLt
  rw [hScBv, Nat.sub_zero] at hEqIter
  change evalMemForLoop env 110 inp.sig_count.toBitVec [111, 112] quorumStep8LoopBody
      [.var 160, .var 161] 0 [0#64, 0#64] mem0 4 =
      ([BitVec.ofInt 64 (evalSigSlots inp).1, (evalSigSlots inp).2.toBitVec], mem0) ∧
      -20 ≤ (evalSigSlots inp).1 ∧ (evalSigSlots inp).1 ≤ 0
  rw [hEqIter]
  have h0_eq : (88#64 + (BitVec.ofNat 64 0 <<< 3#64) : BitVec 64) = 88#64 := rfl
  have h1_eq : (88#64 + (BitVec.ofNat 64 1 <<< 3#64) : BitVec 64) = 96#64 := rfl
  have h2_eq : (88#64 + (BitVec.ofNat 64 2 <<< 3#64) : BitVec 64) = 104#64 := rfl
  have h3_eq : (88#64 + (BitVec.ofNat 64 3 <<< 3#64) : BitVec 64) = 112#64 := rfl
  have s0_spec := hStep 0 (by omega) ((0 : Int), (0 : UInt64)) (by omega) (by omega)
  rw [h0_eq] at s0_spec
  have s0_eq : evalLoopBodyStep env 110 [111, 112] quorumStep8LoopBody [.var 160, .var 161]
      (BitVec.ofNat 64 0) ([0#64, 0#64], mem0) =
      ([BitVec.ofInt 64 (evalSlotStep (0, 0) inp.slot0).1, (evalSlotStep (0, 0) inp.slot0).2.toBitVec], mem0) :=
    s0_spec.1
  have s1_spec := hStep 1 (by omega) (evalSlotStep (0, 0) inp.slot0) s0_spec.2.1 s0_spec.2.2
  rw [h1_eq] at s1_spec
  have s1_eq : evalLoopBodyStep env 110 [111, 112] quorumStep8LoopBody [.var 160, .var 161]
      (BitVec.ofNat 64 1)
      ([BitVec.ofInt 64 (evalSlotStep (0, 0) inp.slot0).1, (evalSlotStep (0, 0) inp.slot0).2.toBitVec], mem0) =
      ([BitVec.ofInt 64 (evalSlotStep (evalSlotStep (0, 0) inp.slot0) inp.slot1).1,
        (evalSlotStep (evalSlotStep (0, 0) inp.slot0) inp.slot1).2.toBitVec], mem0) :=
    s1_spec.1
  have s2_spec := hStep 2 (by omega) (evalSlotStep (evalSlotStep (0, 0) inp.slot0) inp.slot1) s1_spec.2.1 s1_spec.2.2
  rw [h2_eq] at s2_spec
  have s2_eq : evalLoopBodyStep env 110 [111, 112] quorumStep8LoopBody [.var 160, .var 161]
      (BitVec.ofNat 64 2)
      ([BitVec.ofInt 64 (evalSlotStep (evalSlotStep (0, 0) inp.slot0) inp.slot1).1,
        (evalSlotStep (evalSlotStep (0, 0) inp.slot0) inp.slot1).2.toBitVec], mem0) =
      ([BitVec.ofInt 64 (evalSlotStep (evalSlotStep (evalSlotStep (0, 0) inp.slot0) inp.slot1) inp.slot2).1,
        (evalSlotStep (evalSlotStep (evalSlotStep (0, 0) inp.slot0) inp.slot1) inp.slot2).2.toBitVec], mem0) :=
    s2_spec.1
  have s3_spec := hStep 3 (by omega) (evalSlotStep (evalSlotStep (evalSlotStep (0, 0) inp.slot0) inp.slot1) inp.slot2) s2_spec.2.1 s2_spec.2.2
  rw [h3_eq] at s3_spec
  have s3_eq : evalLoopBodyStep env 110 [111, 112] quorumStep8LoopBody [.var 160, .var 161]
      (BitVec.ofNat 64 3)
      ([BitVec.ofInt 64 (evalSlotStep (evalSlotStep (evalSlotStep (0, 0) inp.slot0) inp.slot1) inp.slot2).1,
        (evalSlotStep (evalSlotStep (evalSlotStep (0, 0) inp.slot0) inp.slot1) inp.slot2).2.toBitVec], mem0) =
      ([BitVec.ofInt 64 (evalSlotStep (evalSlotStep (evalSlotStep (evalSlotStep (0, 0) inp.slot0) inp.slot1) inp.slot2) inp.slot3).1,
        (evalSlotStep (evalSlotStep (evalSlotStep (evalSlotStep (0, 0) inp.slot0) inp.slot1) inp.slot2) inp.slot3).2.toBitVec], mem0) :=
    s3_spec.1
  have hCases : inp.sig_count.toNat = 0 ∨ inp.sig_count.toNat = 1 ∨ inp.sig_count.toNat = 2 ∨
      inp.sig_count.toNat = 3 ∨ inp.sig_count.toNat = 4 := by omega
  rcases hCases with hn | hn | hn | hn | hn
  · unfold evalSigSlots; rw [hn]; simp [evalIterFrom]
  · unfold evalSigSlots; rw [hn]; simp only [evalIterFrom, Nat.zero_lt_one, ↓reduceIte,
      show ¬ (1 < 1) by omega, show ¬ (2 < 1) by omega, show ¬ (3 < 1) by omega]
    exact ⟨s0_eq, s0_spec.2.1, s0_spec.2.2⟩
  · unfold evalSigSlots; rw [hn]; simp only [evalIterFrom,
      show 0 < 2 by omega, show 1 < 2 by omega, show ¬ (2 < 2) by omega, show ¬ (3 < 2) by omega, ↓reduceIte]
    have h1n : (0 + 1 : Nat) = 1 := rfl
    rw [h1n, s0_eq, s1_eq]
    exact ⟨rfl, s1_spec.2.1, s1_spec.2.2⟩
  · unfold evalSigSlots; rw [hn]; simp only [evalIterFrom,
      show 0 < 3 by omega, show 1 < 3 by omega, show 2 < 3 by omega, show ¬ (3 < 3) by omega, ↓reduceIte]
    have h1n : (0 + 1 : Nat) = 1 := rfl
    have h2n : (1 + 1 : Nat) = 2 := rfl
    rw [h1n, h2n, s0_eq, s1_eq, s2_eq]
    exact ⟨rfl, s2_spec.2.1, s2_spec.2.2⟩
  · unfold evalSigSlots; rw [hn]; simp only [evalIterFrom,
      show 0 < 4 by omega, show 1 < 4 by omega, show 2 < 4 by omega, show 3 < 4 by omega, ↓reduceIte]
    have h1n : (0 + 1 : Nat) = 1 := rfl
    have h2n : (1 + 1 : Nat) = 2 := rfl
    have h3n : (2 + 1 : Nat) = 3 := rfl
    rw [h1n, h2n, h3n, s0_eq, s1_eq, s2_eq, s3_eq]
    exact ⟨rfl, s3_spec.2.1, s3_spec.2.2⟩

private theorem eval_quorumStep10_loop (env : MemEnv) (mem0 : Mem)
    (req reqLen : BitVec 64)
    (hReq : lookupMemEnv env 0 = req)
    (hSc : lookupMemEnv env 20 = (quorumInputOfMem mem0 req reqLen).sig_count.toBitVec) :
    let inp := quorumInputOfMem mem0 req reqLen
    let fin := evalMemForLoop env 210 4#64 [211]
      quorumStep10LoopBody [.var 222] 0 [inp.reserved_zero.toBitVec] mem0 4
    fin.2 = mem0 ∧
    (fin.1.head! == 0#64) = decide (inp.reserved_zero = 0 ∧ unusedSlotsZero inp) := by
  let inp := quorumInputOfMem mem0 req reqLen
  dsimp only [evalMemForLoop, evalMemForLoopAux, quorumStep10LoopBody, emitUle,
    List.cons_append, List.nil_append, evalMemStmts, evalMemStmt, evalMemOperand,
    lookupMemEnv, evalMemBinOp, evalOperands, condVals, bindMany]
  simp only [hReq, hSc, condMem_same, bv64_sle_xor_signBit, cond_one_zero_ne_zero]
  have hc0 : BitVec.slt 0#64 4#64 = true := bv64_slt_ofNat_small (a := 0) (b := 4) (by omega) (by omega)
  have hc1 : BitVec.slt 1#64 4#64 = true := bv64_slt_ofNat_small (a := 1) (b := 4) (by omega) (by omega)
  have hc2 : BitVec.slt 2#64 4#64 = true := bv64_slt_ofNat_small (a := 2) (b := 4) (by omega) (by omega)
  have hc3 : BitVec.slt 3#64 4#64 = true := bv64_slt_ofNat_small (a := 3) (b := 4) (by omega) (by omega)
  simp only [hc0, hc1, hc2, hc3, Bool.cond_true]
  have ho0 : (((88#64 + (0#64 <<< (3#64 &&& 63#64))) &&& 127#64) >>> (3#64 &&& 63#64)) <<< 3#64 = 88#64 := rfl
  have ho1 : (((88#64 + (1#64 <<< (3#64 &&& 63#64))) &&& 127#64) >>> (3#64 &&& 63#64)) <<< 3#64 = 96#64 := rfl
  have ho2 : (((88#64 + (2#64 <<< (3#64 &&& 63#64))) &&& 127#64) >>> (3#64 &&& 63#64)) <<< 3#64 = 104#64 := rfl
  have ho3 : (((88#64 + (3#64 <<< (3#64 &&& 63#64))) &&& 127#64) >>> (3#64 &&& 63#64)) <<< 3#64 = 112#64 := rfl
  rw [ho0, ho1, ho2, ho3]
  refine ⟨trivial, ?_⟩
  dsimp only [List.head!]
  have hu0 : BitVec.ule inp.sig_count.toBitVec 0#64 = decide (inp.sig_count ≤ 0) := bv_ule_uint64_iff inp.sig_count 0
  have hu1 : BitVec.ule inp.sig_count.toBitVec 1#64 = decide (inp.sig_count ≤ 1) := bv_ule_uint64_iff inp.sig_count 1
  have hu2 : BitVec.ule inp.sig_count.toBitVec 2#64 = decide (inp.sig_count ≤ 2) := bv_ule_uint64_iff inp.sig_count 2
  have hu3 : BitVec.ule inp.sig_count.toBitVec 3#64 = decide (inp.sig_count ≤ 3) := bv_ule_uint64_iff inp.sig_count 3
  rw [hu0, hu1, hu2, hu3]
  have hOrZero : ∀ a b : BitVec 64, ((a ||| b) = 0#64) ↔ (a = 0#64 ∧ b = 0#64) := by
    intro a b
    constructor
    · intro h
      have h1 : ∀ i, i < 64 → a.getLsbD i = false ∧ b.getLsbD i = false := by
        intro i hi
        have hg := congrArg (fun v => v.getLsbD i) h
        rw [BitVec.getLsbD_or] at hg
        simp only [BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hg
        exact hg
      exact ⟨BitVec.eq_of_getLsbD_eq (fun i hi => by rw [(h1 i hi).1]; simp),
             BitVec.eq_of_getLsbD_eq (fun i hi => by rw [(h1 i hi).2]; simp)⟩
    · rintro ⟨rfl, rfl⟩; rfl
  have hSlotEq : ∀ off : BitVec 64,
      (readU64 mem0 (req + off) = 0#64) ↔ slotIsZero (sigSlotOfMem mem0 req off) := by
    intro off
    rw [readU64_eq_zero_iff_readU32_pair mem0 (req + off)]
    have hassoc : (req + off) + 4#64 = req + (off + 4#64) := BitVec.add_assoc req off 4#64
    rw [hassoc]
    unfold slotIsZero sigSlotOfMem
    constructor
    · rintro ⟨hA, hB⟩
      exact ⟨UInt32.eq_of_toBitVec_eq hA, UInt32.eq_of_toBitVec_eq hB⟩
    · rintro ⟨hA, hB⟩
      exact ⟨congrArg UInt32.toBitVec hA, congrArg UInt32.toBitVec hB⟩
  have hMain : ∀ (x : BitVec 64), (x == 0#64) = decide (x = 0#64) := by
    intro x; by_cases h : x = 0#64 <;> simp [h]
  rw [hMain]
  apply decide_eq_decide.mpr
  have hCondOr : ∀ (b : Bool) (acc w : BitVec 64),
      ((cond b (acc ||| w) acc) = 0#64) ↔ (acc = 0#64 ∧ (b = true → w = 0#64)) := by
    intro b acc w
    cases b
    · simp
    · simp [hOrZero]
  rw [hCondOr, hCondOr, hCondOr, hCondOr]
  simp only [decide_eq_true_eq, hSlotEq]
  have hResZero : (inp.reserved_zero.toBitVec = 0#64) ↔ (inp.reserved_zero = 0) :=
    ⟨fun h => UInt64.eq_of_toBitVec_eq h, fun h => congrArg UInt64.toBitVec h⟩
  rw [hResZero]
  unfold unusedSlotsZero
  constructor
  · rintro ⟨⟨⟨⟨hR, h0⟩, h1⟩, h2⟩, h3⟩
    exact ⟨hR, h0, h1, h2, h3⟩
  · rintro ⟨hR, h0, h1, h2, h3⟩
    exact ⟨⟨⟨⟨hR, h0⟩, h1⟩, h2⟩, h3⟩

private theorem eval_quorumSteps2to7 (env : MemEnv) (mem0 : Mem)
    (req reqLen : BitVec 64)
    (h10 : lookupMemEnv env 10 = (quorumInputOfMem mem0 req reqLen).action_tier.toBitVec)
    (h11 : lookupMemEnv env 11 = (quorumInputOfMem mem0 req reqLen).now.toBitVec)
    (h12 : lookupMemEnv env 12 = (quorumInputOfMem mem0 req reqLen).expires_at.toBitVec)
    (h13 : lookupMemEnv env 13 = (quorumInputOfMem mem0 req reqLen).requested_ttl.toBitVec)
    (h14 : lookupMemEnv env 14 = (quorumInputOfMem mem0 req reqLen).approved_ttl.toBitVec)
    (h15 : lookupMemEnv env 15 = (quorumInputOfMem mem0 req reqLen).max_ttl.toBitVec)
    (h16 : lookupMemEnv env 16 = (quorumInputOfMem mem0 req reqLen).nonce_seq.toBitVec)
    (h17 : lookupMemEnv env 17 = (quorumInputOfMem mem0 req reqLen).last_seen_nonce.toBitVec)
    (h18 : lookupMemEnv env 18 = (quorumInputOfMem mem0 req reqLen).expected_host.toBitVec)
    (h19 : lookupMemEnv env 19 = (quorumInputOfMem mem0 req reqLen).signed_host.toBitVec)
    (h20 : lookupMemEnv env 20 = (quorumInputOfMem mem0 req reqLen).sig_count.toBitVec)
    (h0 : lookupMemEnv env 0 = req)
    (h21 : lookupMemEnv env 21 = (quorumInputOfMem mem0 req reqLen).reserved_zero.toBitVec) :
    let inp := quorumInputOfMem mem0 req reqLen
    let fin := evalMemStmts { env := env, mem := mem0 } quorumSteps2to7Stmts
    let expectedDec : Int :=
      if inp.action_tier ≤ 2 then
        if inp.now < inp.expires_at ∧ inp.expires_at - inp.now ≤ inp.max_ttl then
          if 1 ≤ inp.approved_ttl ∧ inp.approved_ttl ≤ inp.requested_ttl ∧
             inp.approved_ttl ≤ inp.expires_at - inp.now ∧
             inp.requested_ttl ≤ inp.max_ttl ∧ inp.max_ttl ≤ 86400 then
            if inp.last_seen_nonce < inp.nonce_seq then
              if inp.signed_host = inp.expected_host ∧ inp.expected_host ≠ 0 then
                if 1 ≤ inp.sig_count ∧ inp.sig_count ≤ 4 then 0 else -7
              else -6
            else -5
          else -4
        else -3
      else -2
    lookupMemEnv fin.env 88 = BitVec.ofInt 64 expectedDec ∧
    lookupMemEnv fin.env 0 = req ∧
    lookupMemEnv fin.env 10 = inp.action_tier.toBitVec ∧
    lookupMemEnv fin.env 14 = inp.approved_ttl.toBitVec ∧
    lookupMemEnv fin.env 20 = inp.sig_count.toBitVec ∧
    lookupMemEnv fin.env 21 = inp.reserved_zero.toBitVec ∧
    fin.mem = mem0 := by
  let inp := quorumInputOfMem mem0 req reqLen
  have hMkEq : ∀ (s : MemExecState), s.mem = mem0 → s = { env := s.env, mem := mem0 } := by
    intro ⟨e, m⟩ hm; simp only at hm; subst hm; rfl
  unfold quorumSteps2to7Stmts
  rw [evalMemStmts_append, evalMemStmts_append, evalMemStmts_append,
      evalMemStmts_append, evalMemStmts_append]
  -- Step 2
  let st2 := evalMemStmts { env := env, mem := mem0 } quorumStep2Stmts
  let d2 : Int := if inp.action_tier ≤ 2 then 0 else -2
  have hS2 : lookupMemEnv st2.env 33 = BitVec.ofInt 64 d2 ∧
      lookupMemEnv st2.env 0 = req ∧ lookupMemEnv st2.env 10 = inp.action_tier.toBitVec ∧
      lookupMemEnv st2.env 11 = inp.now.toBitVec ∧ lookupMemEnv st2.env 12 = inp.expires_at.toBitVec ∧
      lookupMemEnv st2.env 13 = inp.requested_ttl.toBitVec ∧ lookupMemEnv st2.env 14 = inp.approved_ttl.toBitVec ∧
      lookupMemEnv st2.env 15 = inp.max_ttl.toBitVec ∧ lookupMemEnv st2.env 16 = inp.nonce_seq.toBitVec ∧
      lookupMemEnv st2.env 17 = inp.last_seen_nonce.toBitVec ∧ lookupMemEnv st2.env 18 = inp.expected_host.toBitVec ∧
      lookupMemEnv st2.env 19 = inp.signed_host.toBitVec ∧ lookupMemEnv st2.env 20 = inp.sig_count.toBitVec ∧
      lookupMemEnv st2.env 21 = inp.reserved_zero.toBitVec ∧ st2.mem = mem0 := by
    dsimp only [st2, quorumStep2Stmts, emitUle, List.cons_append, List.nil_append,
      evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv, evalMemBinOp]
    simp only [h0, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21,
      condMem_same, bv64_sle_xor_signBit, cond_one_zero_ne_zero]
    have cTier : BitVec.ule inp.action_tier.toBitVec 2#64 = decide (inp.action_tier ≤ 2) :=
      bv_ule_uint64_iff inp.action_tier 2
    rw [cTier]
    refine ⟨?_, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    by_cases h : inp.action_tier ≤ 2 <;> simp [d2, h]
  rcases hS2 with ⟨h33, s2_0, s2_10, s2_11, s2_12, s2_13, s2_14, s2_15, s2_16, s2_17, s2_18, s2_19, s2_20, s2_21, s2_m⟩
  -- Step 3
  let st3 := evalMemStmts st2 quorumStep3Stmts
  let d3 : Int := if inp.action_tier ≤ 2 then
      if inp.now < inp.expires_at ∧ inp.expires_at - inp.now ≤ inp.max_ttl then 0 else -3
    else -2
  have hS3 : lookupMemEnv st3.env 35 = BitVec.ofInt 64 d3 ∧
      (d3 = 0 → lookupMemEnv st3.env 36 = (inp.expires_at - inp.now).toBitVec) ∧
      lookupMemEnv st3.env 0 = req ∧ lookupMemEnv st3.env 10 = inp.action_tier.toBitVec ∧
      lookupMemEnv st3.env 13 = inp.requested_ttl.toBitVec ∧ lookupMemEnv st3.env 14 = inp.approved_ttl.toBitVec ∧
      lookupMemEnv st3.env 15 = inp.max_ttl.toBitVec ∧ lookupMemEnv st3.env 16 = inp.nonce_seq.toBitVec ∧
      lookupMemEnv st3.env 17 = inp.last_seen_nonce.toBitVec ∧ lookupMemEnv st3.env 18 = inp.expected_host.toBitVec ∧
      lookupMemEnv st3.env 19 = inp.signed_host.toBitVec ∧ lookupMemEnv st3.env 20 = inp.sig_count.toBitVec ∧
      lookupMemEnv st3.env 21 = inp.reserved_zero.toBitVec ∧ st3.mem = mem0 := by
    have hEq := hMkEq st2 s2_m
    dsimp only [st3]; rw [hEq]
    dsimp only [quorumStep3Stmts, emitUlt, emitUle, List.cons_append, List.nil_append,
      evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv, evalMemBinOp, evalOperands, condVals, bindMany]
    simp only [h33, s2_0, s2_10, s2_11, s2_12, s2_13, s2_14, s2_15, s2_16, s2_17, s2_18, s2_19, s2_20, s2_21,
      condMem_same, bv64_sle_xor_signBit, bv64_slt_xor_signBit, cond_one_zero_ne_zero]
    have hSub : inp.expires_at.toBitVec - inp.now.toBitVec = (inp.expires_at - inp.now).toBitVec := rfl
    rw [hSub, bv_ult_uint64_iff, bv_ule_uint64_iff]
    refine ⟨?_, ?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    · by_cases p1 : inp.action_tier ≤ 2
      · have hd2 : d2 = 0 := by simp [d2, p1]
        have h0eq : (BitVec.ofInt 64 0 == 0#64) = true := rfl
        rw [hd2, h0eq]
        by_cases p2a : inp.now < inp.expires_at
        · by_cases p2b : inp.expires_at - inp.now ≤ inp.max_ttl <;> simp [d3, p1, p2a, p2b]
        · simp [d3, p1, p2a]
      · have hd2 : d2 = -2 := by simp [d2, p1]
        have hne : (BitVec.ofInt 64 (-2) == 0#64) = false :=
          ofInt64_eq_zero_iff_small (d := -2) (by omega) (by omega)
        rw [hd2, hne]; simp [d3, p1]
    · intro hd30
      by_cases p1 : inp.action_tier ≤ 2
      · have hd2 : d2 = 0 := by simp [d2, p1]
        have h0eq : (BitVec.ofInt 64 0 == 0#64) = true := rfl
        by_cases p2a : inp.now < inp.expires_at
        · simp [hd2, p2a]
        · exfalso; simp [d3, p1, p2a] at hd30
      · exfalso; simp [d3, p1] at hd30
  rcases hS3 with ⟨h35, h36, s3_0, s3_10, s3_13, s3_14, s3_15, s3_16, s3_17, s3_18, s3_19, s3_20, s3_21, s3_m⟩
  -- Step 4
  let st4 := evalMemStmts st3 quorumStep4Stmts
  let d4 : Int := if d3 = 0 then
      if 1 ≤ inp.approved_ttl ∧ inp.approved_ttl ≤ inp.requested_ttl ∧
         inp.approved_ttl ≤ inp.expires_at - inp.now ∧
         inp.requested_ttl ≤ inp.max_ttl ∧ inp.max_ttl ≤ 86400 then 0 else -4
    else d3
  have hd3Bounds : -20 ≤ d3 ∧ d3 ≤ 0 := by
    dsimp only [d3]; split
    · split <;> omega
    · omega
  have hS4 : lookupMemEnv st4.env 51 = BitVec.ofInt 64 d4 ∧
      lookupMemEnv st4.env 0 = req ∧ lookupMemEnv st4.env 10 = inp.action_tier.toBitVec ∧
      lookupMemEnv st4.env 14 = inp.approved_ttl.toBitVec ∧ lookupMemEnv st4.env 16 = inp.nonce_seq.toBitVec ∧
      lookupMemEnv st4.env 17 = inp.last_seen_nonce.toBitVec ∧ lookupMemEnv st4.env 18 = inp.expected_host.toBitVec ∧
      lookupMemEnv st4.env 19 = inp.signed_host.toBitVec ∧ lookupMemEnv st4.env 20 = inp.sig_count.toBitVec ∧
      lookupMemEnv st4.env 21 = inp.reserved_zero.toBitVec ∧ st4.mem = mem0 := by
    have hEq := hMkEq st3 s3_m
    dsimp only [st4]; rw [hEq]
    dsimp only [quorumStep4Stmts, emitUle, List.cons_append, List.nil_append,
      evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv, evalMemBinOp]
    simp only [h35, s3_0, s3_10, s3_13, s3_14, s3_15, s3_16, s3_17, s3_18, s3_19, s3_20, s3_21,
      condMem_same, bv64_sle_xor_signBit, cond_one_zero_and, cond_one_zero_ne_zero]
    rw [ofInt64_eq_zero_iff_small hd3Bounds.1 hd3Bounds.2]
    refine ⟨?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    by_cases c3 : d3 = 0
    · simp only [c3, decide_true, Bool.cond_true, d4, ↓reduceIte]
      have u1 : BitVec.ule 1#64 inp.approved_ttl.toBitVec = decide (1 ≤ inp.approved_ttl) :=
        bv_ule_uint64_iff 1 inp.approved_ttl
      have u2 : BitVec.ule inp.approved_ttl.toBitVec inp.requested_ttl.toBitVec =
          decide (inp.approved_ttl ≤ inp.requested_ttl) :=
        bv_ule_uint64_iff inp.approved_ttl inp.requested_ttl
      have u3 : BitVec.ule inp.approved_ttl.toBitVec (inp.expires_at - inp.now).toBitVec =
          decide (inp.approved_ttl ≤ inp.expires_at - inp.now) :=
        bv_ule_uint64_iff inp.approved_ttl (inp.expires_at - inp.now)
      have u4 : BitVec.ule inp.requested_ttl.toBitVec inp.max_ttl.toBitVec =
          decide (inp.requested_ttl ≤ inp.max_ttl) :=
        bv_ule_uint64_iff inp.requested_ttl inp.max_ttl
      have u5 : BitVec.ule inp.max_ttl.toBitVec 86400#64 = decide (inp.max_ttl ≤ 86400) :=
        bv_ule_uint64_iff inp.max_ttl 86400
      rw [h36 c3, u1, u2, u3, u4, u5]
      by_cases p : 1 ≤ inp.approved_ttl ∧ inp.approved_ttl ≤ inp.requested_ttl ∧
          inp.approved_ttl ≤ inp.expires_at - inp.now ∧
          inp.requested_ttl ≤ inp.max_ttl ∧ inp.max_ttl ≤ 86400
      · simp [p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2]
      · have hF : ((((decide (1 ≤ inp.approved_ttl) && decide (inp.approved_ttl ≤ inp.requested_ttl)) &&
            decide (inp.approved_ttl ≤ inp.expires_at - inp.now)) &&
            decide (inp.requested_ttl ≤ inp.max_ttl)) && decide (inp.max_ttl ≤ 86400)) = false := by
          by_cases a1 : 1 ≤ inp.approved_ttl
          · by_cases a2 : inp.approved_ttl ≤ inp.requested_ttl
            · by_cases a3 : inp.approved_ttl ≤ inp.expires_at - inp.now
              · by_cases a4 : inp.requested_ttl ≤ inp.max_ttl
                · have a5 : ¬ (inp.max_ttl ≤ 86400) := fun a5 => p ⟨a1, a2, a3, a4, a5⟩
                  simp [a1, a2, a3, a4, a5]
                · simp [a1, a2, a3, a4]
              · simp [a1, a2, a3]
            · simp [a1, a2]
          · simp [a1]
        simp [p, hF]
    · simp [c3, d4]
  rcases hS4 with ⟨h51, s4_0, s4_10, s4_14, s4_16, s4_17, s4_18, s4_19, s4_20, s4_21, s4_m⟩
  -- Step 5
  let st5 := evalMemStmts st4 quorumStep5Stmts
  let d5 : Int := if d4 = 0 then if inp.last_seen_nonce < inp.nonce_seq then 0 else -5 else d4
  have hd4Bounds : -20 ≤ d4 ∧ d4 ≤ 0 := by
    dsimp only [d4]; split
    · split <;> omega
    · exact hd3Bounds
  have hS5 : lookupMemEnv st5.env 76 = BitVec.ofInt 64 d5 ∧
      lookupMemEnv st5.env 0 = req ∧ lookupMemEnv st5.env 10 = inp.action_tier.toBitVec ∧
      lookupMemEnv st5.env 14 = inp.approved_ttl.toBitVec ∧ lookupMemEnv st5.env 18 = inp.expected_host.toBitVec ∧
      lookupMemEnv st5.env 19 = inp.signed_host.toBitVec ∧ lookupMemEnv st5.env 20 = inp.sig_count.toBitVec ∧
      lookupMemEnv st5.env 21 = inp.reserved_zero.toBitVec ∧ st5.mem = mem0 := by
    have hEq := hMkEq st4 s4_m
    dsimp only [st5]; rw [hEq]
    dsimp only [quorumStep5Stmts, emitUlt, List.cons_append, List.nil_append,
      evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv, evalMemBinOp]
    simp only [h51, s4_0, s4_10, s4_14, s4_16, s4_17, s4_18, s4_19, s4_20, s4_21,
      condMem_same, bv64_slt_xor_signBit, cond_one_zero_ne_zero]
    rw [ofInt64_eq_zero_iff_small hd4Bounds.1 hd4Bounds.2, bv_ult_uint64_iff]
    refine ⟨?_, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    by_cases c4 : d4 = 0
    · by_cases p : inp.last_seen_nonce < inp.nonce_seq <;> simp [d5, c4, p]
    · simp [d5, c4]
  rcases hS5 with ⟨h76, s5_0, s5_10, s5_14, s5_18, s5_19, s5_20, s5_21, s5_m⟩
  -- Step 6
  let st6 := evalMemStmts st5 quorumStep6Stmts
  let d6 : Int := if d5 = 0 then if inp.signed_host = inp.expected_host ∧ inp.expected_host ≠ 0 then 0 else -6 else d5
  have hd5Bounds : -20 ≤ d5 ∧ d5 ≤ 0 := by
    dsimp only [d5]; split
    · split <;> omega
    · exact hd4Bounds
  have hS6 : lookupMemEnv st6.env 82 = BitVec.ofInt 64 d6 ∧
      lookupMemEnv st6.env 0 = req ∧ lookupMemEnv st6.env 10 = inp.action_tier.toBitVec ∧
      lookupMemEnv st6.env 14 = inp.approved_ttl.toBitVec ∧ lookupMemEnv st6.env 20 = inp.sig_count.toBitVec ∧
      lookupMemEnv st6.env 21 = inp.reserved_zero.toBitVec ∧ st6.mem = mem0 := by
    have hEq := hMkEq st5 s5_m
    dsimp only [st6]; rw [hEq]
    dsimp only [quorumStep6Stmts, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv, evalMemBinOp]
    simp only [h76, s5_0, s5_10, s5_14, s5_18, s5_19, s5_20, s5_21,
      condMem_same, cond_one_zero_and, cond_one_zero_ne_zero]
    have hH2 : (inp.expected_host.toBitVec != 0#64) = decide (inp.expected_host ≠ 0) :=
      bv_ne_uint64_iff inp.expected_host 0
    rw [ofInt64_eq_zero_iff_small hd5Bounds.1 hd5Bounds.2, bv_eq_uint64_iff, hH2]
    refine ⟨?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
    by_cases c5 : d5 = 0
    · by_cases p : inp.signed_host = inp.expected_host ∧ inp.expected_host ≠ 0
      · simp [d6, c5, p.1, p.2]
      · simp [d6, c5, p]
    · simp [d6, c5]
  rcases hS6 with ⟨h82, s6_0, s6_10, s6_14, s6_20, s6_21, s6_m⟩
  -- Step 7
  have hd6Bounds : -20 ≤ d6 ∧ d6 ≤ 0 := by
    dsimp only [d6]; split
    · split <;> omega
    · exact hd5Bounds
  have hEq6 := hMkEq st6 s6_m
  change lookupMemEnv (evalMemStmts st6 quorumStep7Stmts).env 88 = _ ∧
    lookupMemEnv (evalMemStmts st6 quorumStep7Stmts).env 0 = req ∧
    lookupMemEnv (evalMemStmts st6 quorumStep7Stmts).env 10 = inp.action_tier.toBitVec ∧
    lookupMemEnv (evalMemStmts st6 quorumStep7Stmts).env 14 = inp.approved_ttl.toBitVec ∧
    lookupMemEnv (evalMemStmts st6 quorumStep7Stmts).env 20 = inp.sig_count.toBitVec ∧
    lookupMemEnv (evalMemStmts st6 quorumStep7Stmts).env 21 = inp.reserved_zero.toBitVec ∧
    (evalMemStmts st6 quorumStep7Stmts).mem = mem0
  rw [hEq6]
  dsimp only [quorumStep7Stmts, emitUle, List.cons_append, List.nil_append,
    evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv, evalMemBinOp]
  simp only [h82, s6_0, s6_10, s6_14, s6_20, s6_21,
    condMem_same, bv64_sle_xor_signBit, cond_one_zero_and, cond_one_zero_ne_zero]
  have hS1 : BitVec.ule 1#64 inp.sig_count.toBitVec = decide (1 ≤ inp.sig_count) :=
    bv_ule_uint64_iff 1 inp.sig_count
  have hS2 : BitVec.ule inp.sig_count.toBitVec 4#64 = decide (inp.sig_count ≤ 4) :=
    bv_ule_uint64_iff inp.sig_count 4
  rw [ofInt64_eq_zero_iff_small hd6Bounds.1 hd6Bounds.2, hS1, hS2]
  refine ⟨?_, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have hStep7Int :
      (if d6 = 0 then (if 1 ≤ inp.sig_count ∧ inp.sig_count ≤ 4 then 0 else -7) else d6) =
      (if inp.action_tier ≤ 2 then
        if inp.now < inp.expires_at ∧ inp.expires_at - inp.now ≤ inp.max_ttl then
          if 1 ≤ inp.approved_ttl ∧ inp.approved_ttl ≤ inp.requested_ttl ∧
             inp.approved_ttl ≤ inp.expires_at - inp.now ∧
             inp.requested_ttl ≤ inp.max_ttl ∧ inp.max_ttl ≤ 86400 then
            if inp.last_seen_nonce < inp.nonce_seq then
              if inp.signed_host = inp.expected_host ∧ inp.expected_host ≠ 0 then
                if 1 ≤ inp.sig_count ∧ inp.sig_count ≤ 4 then 0 else -7
              else -6
            else -5
          else -4
        else -3
      else -2) := by
    dsimp only [d6, d5, d4, d3]
    split
    · split
      · simp only [↓reduceIte]
        split
        · simp only [↓reduceIte]
          split
          · simp only [↓reduceIte]
            split
            · simp only [↓reduceIte]
            · simp only [show (-6 : Int) ≠ 0 by decide, ↓reduceIte]
          · simp only [show (-5 : Int) ≠ 0 by decide, ↓reduceIte]
        · simp only [show (-4 : Int) ≠ 0 by decide, ↓reduceIte]
      · simp only [show (-3 : Int) ≠ 0 by decide, ↓reduceIte]
    · simp only [show (-2 : Int) ≠ 0 by decide, ↓reduceIte]
  rw [← hStep7Int]
  by_cases h6 : d6 = 0
  · simp only [h6, decide_true, Bool.cond_true, ↓reduceIte]
    by_cases p6 : 1 ≤ inp.sig_count ∧ inp.sig_count ≤ 4
    · simp [p6.1, p6.2]
    · have hF : (decide (1 ≤ inp.sig_count) && decide (inp.sig_count ≤ 4)) = false := by
        by_cases a1 : 1 ≤ inp.sig_count
        · have a2 : ¬ (inp.sig_count ≤ 4) := fun a2 => p6 ⟨a1, a2⟩
          simp [a1, a2]
        · simp [a1]
      simp [p6, hF]
  · simp [h6]

private theorem eval_quorumSteps8to10 (env : MemEnv) (mem0 : Mem)
    (req reqLen : BitVec 64)
    (dec7 : Int) (hLo : -20 ≤ dec7) (hHi : dec7 ≤ 0)
    (hDec7Ok : dec7 = 0 → (quorumInputOfMem mem0 req reqLen).sig_count ≤ 4)
    (h88 : lookupMemEnv env 88 = BitVec.ofInt 64 dec7)
    (h0 : lookupMemEnv env 0 = req)
    (h10 : lookupMemEnv env 10 = (quorumInputOfMem mem0 req reqLen).action_tier.toBitVec)
    (h14 : lookupMemEnv env 14 = (quorumInputOfMem mem0 req reqLen).approved_ttl.toBitVec)
    (h20 : lookupMemEnv env 20 = (quorumInputOfMem mem0 req reqLen).sig_count.toBitVec)
    (h21 : lookupMemEnv env 21 = (quorumInputOfMem mem0 req reqLen).reserved_zero.toBitVec) :
    let inp := quorumInputOfMem mem0 req reqLen
    let fin := evalMemStmts { env := env, mem := mem0 }
      (quorumStep8Stmts ++ quorumStep9Stmts ++ quorumStep10Stmts)
    let expectedDec : Int :=
      if dec7 = 0 then
        let slotRes := evalSigSlots inp
        if slotRes.1 = 0 then
          let mask := slotRes.2
          let tierDec : Int :=
            if inp.action_tier = 0 then
              if (mask &&& 1) ≠ 0 then 0 else -11
            else if inp.action_tier = 1 then
              if (mask &&& 5) ≠ 0 then 0 else -12
            else
              if 2 ≤ popcount4 mask then 0 else -13
          if tierDec = 0 then
            if inp.reserved_zero = 0 ∧ unusedSlotsZero inp then 0 else -14
          else tierDec
        else slotRes.1
      else dec7
    lookupMemEnv fin.env 206 = BitVec.ofInt 64 expectedDec ∧
    fin.mem = mem0 := by
  let inp := quorumInputOfMem mem0 req reqLen
  have hMkEq : ∀ (s : MemExecState), s.mem = mem0 → s = { env := s.env, mem := mem0 } := by
    intro ⟨e, m⟩ hm; simp only at hm; subst hm; rfl
  rw [evalMemStmts_append, evalMemStmts_append]
  -- Step 8
  have h8Eq : (BitVec.ofInt 64 dec7 == 0#64) = decide (dec7 = 0) :=
    ofInt64_eq_zero_iff_small hLo hHi
  by_cases hD7 : dec7 = 0
  · subst hD7
    have hScLe4 : inp.sig_count ≤ 4 := hDec7Ok rfl
    have h0bv : BitVec.ofInt 64 0 = 0#64 := rfl
    -- Evaluate Step 8
    let st8 := evalMemStmts { env := env, mem := mem0 } quorumStep8Stmts
    have hS8 :
        lookupMemEnv st8.env 101 = BitVec.ofInt 64 (evalSigSlots inp).1 ∧
        lookupMemEnv st8.env 102 = (evalSigSlots inp).2.toBitVec ∧
        lookupMemEnv st8.env 103 = BitVec.ofNat 64 (popcount4 (evalSigSlots inp).2) ∧
        lookupMemEnv st8.env 0 = req ∧
        lookupMemEnv st8.env 10 = inp.action_tier.toBitVec ∧
        lookupMemEnv st8.env 14 = inp.approved_ttl.toBitVec ∧
        lookupMemEnv st8.env 20 = inp.sig_count.toBitVec ∧
        lookupMemEnv st8.env 21 = inp.reserved_zero.toBitVec ∧
        st8.mem = mem0 ∧ -20 ≤ (evalSigSlots inp).1 ∧ (evalSigSlots inp).1 ≤ 0 := by
      have hLoop := eval_quorumStep8_loop ((100, 1#64) :: env) mem0 req reqLen h0 hScLe4
      rcases hLoop with ⟨hLoopEq, hLoopLo, hLoopHi⟩
      dsimp only [st8, quorumStep8Stmts, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
        evalMemBinOp, List.map]
      simp only [h88, h0bv, h20, beq_self_eq_true, Bool.cond_true]
      have h1ne : (1#64 != 0#64) = true := rfl
      rw [h1ne]
      have hLoopEq' :
          evalMemForLoopAux
            (fun iBv cur =>
              let bodyEnv := (110, iBv) :: bindMany ((100, 1#64) :: env) [111, 112] cur.1
              let afterBody := evalMemStmts { env := bodyEnv, mem := cur.2 } quorumStep8LoopBody
              (evalOperands afterBody.env [.var 160, .var 161], afterBody.mem))
            inp.sig_count.toBitVec 0 [0#64, 0#64] mem0 4 =
          ([BitVec.ofInt 64 (evalSigSlots inp).1, (evalSigSlots inp).2.toBitVec], mem0) := hLoopEq
      rw [hLoopEq']
      dsimp only [bindMany, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv, evalMemBinOp,
        evalOperands, condVals]
      have hs1 : (1#64 &&& 63#64 : BitVec 64) = 1#64 := rfl
      have hs2 : (2#64 &&& 63#64 : BitVec 64) = 2#64 := rfl
      have hs3 : (3#64 &&& 63#64 : BitVec 64) = 3#64 := rfl
      rw [hs1, hs2, hs3, bv64_popcount4_eq (evalSigSlots inp).2]
      exact ⟨rfl, rfl, rfl, h0, h10, h14, h20, h21, rfl, hLoopLo, hLoopHi⟩
    rcases hS8 with ⟨h101, h102, h103, h0', h10', h14', h20', h21', hmem8, hSlotLo, hSlotHi⟩
    -- Evaluate Step 9
    let slotRes := evalSigSlots inp
    let tierDec : Int :=
      if inp.action_tier = 0 then
        if (slotRes.2 &&& 1) ≠ 0 then 0 else -11
      else if inp.action_tier = 1 then
        if (slotRes.2 &&& 5) ≠ 0 then 0 else -12
      else
        if 2 ≤ popcount4 slotRes.2 then 0 else -13
    let dec9 : Int := if slotRes.1 = 0 then tierDec else slotRes.1
    let st9 := evalMemStmts st8 quorumStep9Stmts
    have hS9 :
        lookupMemEnv st9.env 186 = BitVec.ofInt 64 dec9 ∧
        lookupMemEnv st9.env 0 = req ∧
        lookupMemEnv st9.env 14 = inp.approved_ttl.toBitVec ∧
        lookupMemEnv st9.env 20 = inp.sig_count.toBitVec ∧
        lookupMemEnv st9.env 21 = inp.reserved_zero.toBitVec ∧
        st9.mem = mem0 ∧ -20 ≤ dec9 ∧ dec9 ≤ 0 := by
      have hSt8Eq := hMkEq st8 hmem8
      dsimp only [st9]; rw [hSt8Eq]
      dsimp only [quorumStep9Stmts, emitUle, List.cons_append, List.nil_append, evalMemStmts,
        evalMemStmt, evalMemOperand, lookupMemEnv, evalMemBinOp]
      simp only [h101, h102, h103, h0', h10', h14', h20', h21', condMem_same,
        bv64_sle_xor_signBit, cond_one_zero_ne_zero]
      have hSlotEq0 : (BitVec.ofInt 64 slotRes.1 == 0#64) = decide (slotRes.1 = 0) :=
        ofInt64_eq_zero_iff_small hSlotLo hSlotHi
      have hT0 : (inp.action_tier.toBitVec == 0#64) = decide (inp.action_tier = 0) :=
        bv_eq_uint64_iff inp.action_tier 0
      have hT1 : (inp.action_tier.toBitVec == 1#64) = decide (inp.action_tier = 1) :=
        bv_eq_uint64_iff inp.action_tier 1
      have hM1 : ((slotRes.2.toBitVec &&& 1#64) != 0#64) = decide ((slotRes.2 &&& 1) ≠ 0) :=
        bv_ne_uint64_iff (slotRes.2 &&& 1) 0
      have hM5 : ((slotRes.2.toBitVec &&& 5#64) != 0#64) = decide ((slotRes.2 &&& 5) ≠ 0) :=
        bv_ne_uint64_iff (slotRes.2 &&& 5) 0
      have hPop : BitVec.ule 2#64 (BitVec.ofNat 64 (popcount4 slotRes.2)) =
          decide (2 ≤ popcount4 slotRes.2) := by
        have hle4 := popcount4_le4 slotRes.2
        simp only [BitVec.ule, BitVec.toNat_ofNat]
        have hmod : popcount4 slotRes.2 % 2 ^ 64 = popcount4 slotRes.2 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
      rw [hSlotEq0, hT0, hT1, hM1, hM5, hPop]
      refine ⟨?_, trivial, trivial, trivial, trivial, trivial, ?_, ?_⟩
      · by_cases hs : slotRes.1 = 0
        · simp only [hs, decide_true, Bool.cond_true, dec9, ↓reduceIte, tierDec]
          by_cases ht0 : inp.action_tier = 0
          · simp only [ht0, decide_true, Bool.cond_true, ↓reduceIte]
            by_cases hm1 : (slotRes.2 &&& 1) ≠ 0 <;> simp [hm1]
          · simp only [ht0, decide_false, Bool.cond_false, ↓reduceIte]
            by_cases ht1 : inp.action_tier = 1
            · simp only [ht1, decide_true, Bool.cond_true, ↓reduceIte]
              by_cases hm5 : (slotRes.2 &&& 5) ≠ 0 <;> simp [hm5]
            · simp only [ht1, decide_false, Bool.cond_false, ↓reduceIte]
              by_cases hp : 2 ≤ popcount4 slotRes.2 <;> simp [hp]
        · simp only [hs, decide_false, Bool.cond_false, dec9, ↓reduceIte]; rfl
      · dsimp only [dec9, tierDec]
        split
        · split
          · split <;> omega
          · split
            · split <;> omega
            · split <;> omega
        · exact hSlotLo
      · dsimp only [dec9, tierDec]
        split
        · split
          · split <;> omega
          · split
            · split <;> omega
            · split <;> omega
        · exact hSlotHi
    rcases hS9 with ⟨h186, h0'', h14'', h20'', h21'', hmem9, hDec9Lo, hDec9Hi⟩
    -- Evaluate Step 10
    have hSt9Eq := hMkEq st9 hmem9
    change lookupMemEnv (evalMemStmts st9 quorumStep10Stmts).env 206 = _ ∧
      (evalMemStmts st9 quorumStep10Stmts).mem = mem0
    rw [hSt9Eq]
    dsimp only [quorumStep10Stmts, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
      evalMemBinOp, List.map]
    simp only [h186, h21'', cond_one_zero_ne_zero]
    have hDec9Eq0 : (BitVec.ofInt 64 dec9 == 0#64) = decide (dec9 = 0) :=
      ofInt64_eq_zero_iff_small hDec9Lo hDec9Hi
    rw [hDec9Eq0]
    have hLoop10 := eval_quorumStep10_loop ((205, cond (decide (dec9 = 0)) 1#64 0#64) :: st9.env)
      mem0 req reqLen h0'' h20''
    rcases hLoop10 with ⟨hL10Mem, hL10Zero⟩
    let loopRes := evalMemForLoopAux
      (fun iBv cur =>
        let bodyEnv := (210, iBv) :: bindMany ((205, cond (decide (dec9 = 0)) 1#64 0#64) :: st9.env) [211] cur.1
        let afterBody := evalMemStmts { env := bodyEnv, mem := cur.2 } quorumStep10LoopBody
        (evalOperands afterBody.env [.var 222], afterBody.mem))
      4#64 0 [inp.reserved_zero.toBitVec] mem0 4
    have hLoopResMem : loopRes.2 = mem0 := hL10Mem
    have hLoopResNonEmpty : ∃ v, loopRes.1 = [v] := by
      dsimp only [loopRes, evalMemForLoopAux, quorumStep10LoopBody, emitUle,
        List.cons_append, List.nil_append, evalMemStmts, evalMemStmt, evalMemOperand,
        lookupMemEnv, evalMemBinOp, evalOperands, condVals, bindMany]
      exact ⟨_, rfl⟩
    rcases hLoopResNonEmpty with ⟨v10, hv10⟩
    have hv10Zero : (v10 == 0#64) = decide (inp.reserved_zero = 0 ∧ unusedSlotsZero inp) := by
      have hhd : loopRes.1.head! = v10 := by rw [hv10]; rfl
      rw [← hhd]; exact hL10Zero
    have hLoopResEq :
        evalMemForLoopAux
          (fun iBv cur =>
            let bodyEnv := (210, iBv) :: bindMany ((205, cond (decide (dec9 = 0)) 1#64 0#64) :: st9.env) [211] cur.1
            let afterBody := evalMemStmts { env := bodyEnv, mem := cur.2 } quorumStep10LoopBody
            (evalOperands afterBody.env [.var 222], afterBody.mem))
          4#64 0 [inp.reserved_zero.toBitVec] mem0 4 = ([v10], mem0) :=
      Prod.ext hv10 hLoopResMem
    rw [hLoopResEq]
    dsimp only [bindMany, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv, evalMemBinOp,
      evalOperands, condVals]
    simp only [h186, condMem_same, hv10Zero, ↓reduceIte]
    refine ⟨?_, trivial⟩
    have hSlotDef : slotRes = evalSigSlots (quorumInputOfMem mem0 req reqLen) := rfl
    by_cases hs : (evalSigSlots (quorumInputOfMem mem0 req reqLen)).1 = 0
    · have hs' : slotRes.1 = 0 := hs
      have hDec9Eq : dec9 = tierDec := by simp [dec9, hs']
      rw [hDec9Eq]
      simp only [hs, ↓reduceIte]
      by_cases ht : tierDec = 0
      · simp only [ht, decide_true, Bool.cond_true]
        have ht' : (if (quorumInputOfMem mem0 req reqLen).action_tier = 0 then
            if ((evalSigSlots (quorumInputOfMem mem0 req reqLen)).2 &&& 1) ≠ 0 then 0 else -11
          else if (quorumInputOfMem mem0 req reqLen).action_tier = 1 then
            if ((evalSigSlots (quorumInputOfMem mem0 req reqLen)).2 &&& 5) ≠ 0 then 0 else -12
          else if 2 ≤ popcount4 (evalSigSlots (quorumInputOfMem mem0 req reqLen)).2 then 0 else -13) = 0 := ht
        simp only [ht', ↓reduceIte]
        by_cases hres : (quorumInputOfMem mem0 req reqLen).reserved_zero = 0 ∧
            unusedSlotsZero (quorumInputOfMem mem0 req reqLen)
        · simp [hres, inp]
        · simp [hres, inp]
      · simp only [ht, decide_false, Bool.cond_false]
        have ht' : ¬ ((if (quorumInputOfMem mem0 req reqLen).action_tier = 0 then
            if ((evalSigSlots (quorumInputOfMem mem0 req reqLen)).2 &&& 1) ≠ 0 then 0 else -11
          else if (quorumInputOfMem mem0 req reqLen).action_tier = 1 then
            if ((evalSigSlots (quorumInputOfMem mem0 req reqLen)).2 &&& 5) ≠ 0 then 0 else -12
          else if 2 ≤ popcount4 (evalSigSlots (quorumInputOfMem mem0 req reqLen)).2 then 0 else -13) = 0) := ht
        simp only [ht', ↓reduceIte]
        rfl
    · have hs' : slotRes.1 ≠ 0 := hs
      simp only [hs, decide_false, Bool.cond_false, ↓reduceIte, dec9, hs']
      rfl
  · -- dec7 ≠ 0: Steps 8, 9, 10 all take their else branches and pass dec7 through unchanged!
    have h8False : (BitVec.ofInt 64 dec7 == 0#64) = false := by
      rw [h8Eq]; exact decide_eq_false hD7
    have h0ne : (0#64 != 0#64) = false := rfl
    -- Step 8 else
    let st8 := evalMemStmts { env := env, mem := mem0 } quorumStep8Stmts
    have hS8 : lookupMemEnv st8.env 101 = BitVec.ofInt 64 dec7 ∧ st8.mem = mem0 := by
      dsimp only [st8, quorumStep8Stmts, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
        evalMemBinOp]
      rw [h88, h8False]
      dsimp only [Bool.cond_false]
      rw [h0ne, condMem_false]
      have hElseOps : evalOperands ((100, 0#64) :: env) [.var 88, .imm 0#64, .imm 0#64] =
          [BitVec.ofInt 64 dec7, 0#64, 0#64] := by
        dsimp only [evalOperands, evalMemOperand, lookupMemEnv]; rw [h88]
      rw [hElseOps, condVals_false_3]
      exact ⟨rfl, rfl⟩
    -- Step 9 else
    let st9 := evalMemStmts st8 quorumStep9Stmts
    have hS9 : lookupMemEnv st9.env 186 = BitVec.ofInt 64 dec7 ∧ st9.mem = mem0 := by
      have hSt8Eq := hMkEq st8 hS8.2
      dsimp only [st9]; rw [hSt8Eq]
      dsimp only [quorumStep9Stmts, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
        evalMemBinOp]
      rw [hS8.1, h8False]
      dsimp only [Bool.cond_false]
      rw [h0ne, condMem_false]
      exact ⟨rfl, rfl⟩
    -- Step 10 else
    have hSt9Eq := hMkEq st9 hS9.2
    change lookupMemEnv (evalMemStmts st9 quorumStep10Stmts).env 206 = _ ∧
      (evalMemStmts st9 quorumStep10Stmts).mem = mem0
    rw [hSt9Eq]
    dsimp only [quorumStep10Stmts, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
      evalMemBinOp]
    rw [hS9.1, h8False]
    dsimp only [Bool.cond_false]
    rw [h0ne, condMem_false]
    have hElseOps2 : evalOperands ((205, 0#64) :: st9.env) [.var 186, .imm 0#64] =
        [BitVec.ofInt 64 dec7, 0#64] := by
      dsimp only [evalOperands, evalMemOperand, lookupMemEnv]; rw [hS9.1]
    rw [hElseOps2, condVals_false_2]
    simp only [hD7, ↓reduceIte]
    exact ⟨rfl, trivial⟩

private theorem eval_aspenQuorumAuth_then (env0 : MemEnv) (mem0 : Mem) (req : BitVec 64)
    (hReq : lookupMemEnv env0 0 = req) :
    let fin := evalMemStmts { env := env0, mem := mem0 }
      (quorumLoadHeaderStmts ++ quorumSteps2to7Stmts ++ quorumStep8Stmts ++
        quorumStep9Stmts ++ quorumStep10Stmts)
    lookupMemEnv fin.env 206 =
      BitVec.ofInt 64 (evalQuorumAuth (quorumInputOfMem mem0 req 128#64)) ∧
    fin.mem = mem0 := by
  have hMkEq : ∀ (s : MemExecState), s.mem = mem0 → s = { env := s.env, mem := mem0 } := by
    intro ⟨e, m⟩ hm; simp only at hm; subst hm; rfl
  have hAssoc : quorumLoadHeaderStmts ++ quorumSteps2to7Stmts ++ quorumStep8Stmts ++
        quorumStep9Stmts ++ quorumStep10Stmts =
      (quorumLoadHeaderStmts ++ quorumSteps2to7Stmts) ++
        (quorumStep8Stmts ++ quorumStep9Stmts ++ quorumStep10Stmts) := by
    simp [List.append_assoc]
  rw [hAssoc, evalMemStmts_append, evalMemStmts_append]
  let stH := evalMemStmts { env := env0, mem := mem0 } quorumLoadHeaderStmts
  have hStH : stH.mem = mem0 ∧
      lookupMemEnv stH.env 0 = req ∧
      lookupMemEnv stH.env 10 = (quorumInputOfMem mem0 req 128#64).action_tier.toBitVec ∧
      lookupMemEnv stH.env 11 = (quorumInputOfMem mem0 req 128#64).now.toBitVec ∧
      lookupMemEnv stH.env 12 = (quorumInputOfMem mem0 req 128#64).expires_at.toBitVec ∧
      lookupMemEnv stH.env 13 = (quorumInputOfMem mem0 req 128#64).requested_ttl.toBitVec ∧
      lookupMemEnv stH.env 14 = (quorumInputOfMem mem0 req 128#64).approved_ttl.toBitVec ∧
      lookupMemEnv stH.env 15 = (quorumInputOfMem mem0 req 128#64).max_ttl.toBitVec ∧
      lookupMemEnv stH.env 16 = (quorumInputOfMem mem0 req 128#64).nonce_seq.toBitVec ∧
      lookupMemEnv stH.env 17 = (quorumInputOfMem mem0 req 128#64).last_seen_nonce.toBitVec ∧
      lookupMemEnv stH.env 18 = (quorumInputOfMem mem0 req 128#64).expected_host.toBitVec ∧
      lookupMemEnv stH.env 19 = (quorumInputOfMem mem0 req 128#64).signed_host.toBitVec ∧
      lookupMemEnv stH.env 20 = (quorumInputOfMem mem0 req 128#64).sig_count.toBitVec ∧
      lookupMemEnv stH.env 21 = (quorumInputOfMem mem0 req 128#64).reserved_zero.toBitVec := by
    dsimp only [stH, quorumLoadHeaderStmts, evalMemStmts, evalMemStmt, evalMemOperand,
      lookupMemEnv, quorumInputOfMem]
    simp only [hReq]
    exact ⟨trivial, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hStH with ⟨hmH, h0, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩
  have hStHEq := hMkEq stH hmH
  change lookupMemEnv (evalMemStmts (evalMemStmts stH quorumSteps2to7Stmts)
      (quorumStep8Stmts ++ quorumStep9Stmts ++ quorumStep10Stmts)).env 206 = _ ∧
    (evalMemStmts (evalMemStmts stH quorumSteps2to7Stmts)
      (quorumStep8Stmts ++ quorumStep9Stmts ++ quorumStep10Stmts)).mem = mem0
  rw [hStHEq]
  have h27 := eval_quorumSteps2to7 stH.env mem0 req 128#64
    h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h0 h21
  let st7 := evalMemStmts { env := stH.env, mem := mem0 } quorumSteps2to7Stmts
  rcases h27 with ⟨h88, h0', h10', h14', h20', h21', hm7⟩
  have hSt7Eq := hMkEq st7 hm7
  change lookupMemEnv (evalMemStmts st7 (quorumStep8Stmts ++ quorumStep9Stmts ++ quorumStep10Stmts)).env 206 = _ ∧
    (evalMemStmts st7 (quorumStep8Stmts ++ quorumStep9Stmts ++ quorumStep10Stmts)).mem = mem0
  rw [hSt7Eq]
  let inp := quorumInputOfMem mem0 req 128#64
  let dec7 : Int :=
    if inp.action_tier ≤ 2 then
      if inp.now < inp.expires_at ∧ inp.expires_at - inp.now ≤ inp.max_ttl then
        if 1 ≤ inp.approved_ttl ∧ inp.approved_ttl ≤ inp.requested_ttl ∧
           inp.approved_ttl ≤ inp.expires_at - inp.now ∧
           inp.requested_ttl ≤ inp.max_ttl ∧ inp.max_ttl ≤ 86400 then
          if inp.last_seen_nonce < inp.nonce_seq then
            if inp.signed_host = inp.expected_host ∧ inp.expected_host ≠ 0 then
              if 1 ≤ inp.sig_count ∧ inp.sig_count ≤ 4 then 0 else -7
            else -6
          else -5
        else -4
      else -3
    else -2
  have hIteB : ∀ {p : Prop} [Decidable p] {a b : Int},
      (-20 ≤ a ∧ a ≤ 0) → (-20 ≤ b ∧ b ≤ 0) →
      (-20 ≤ (if p then a else b) ∧ (if p then a else b) ≤ 0) := by
    intro p _ a b ha hb; by_cases hp : p <;> simp [hp, ha, hb]
  have hBounds : -20 ≤ dec7 ∧ dec7 ≤ 0 := by
    dsimp only [dec7]
    exact hIteB (hIteB (hIteB (hIteB (hIteB (hIteB (by omega) (by omega)) (by omega))
      (by omega)) (by omega)) (by omega)) (by omega)
  have hOkLe4 : dec7 = 0 → inp.sig_count ≤ 4 := by
    intro h0
    dsimp only [dec7] at h0
    have ⟨_, h0⟩ := ite_eq_zero_of_ne (by decide) h0
    have ⟨_, h0⟩ := ite_eq_zero_of_ne (by decide) h0
    have ⟨_, h0⟩ := ite_eq_zero_of_ne (by decide) h0
    have ⟨_, h0⟩ := ite_eq_zero_of_ne (by decide) h0
    have ⟨_, h0⟩ := ite_eq_zero_of_ne (by decide) h0
    have ⟨hSc, _⟩ := ite_eq_zero_of_ne (by decide) h0
    exact hSc.2
  have h810 := eval_quorumSteps8to10 st7.env mem0 req 128#64 dec7 hBounds.1 hBounds.2 hOkLe4
    h88 h0' h10' h14' h20' h21'
  refine ⟨?_, h810.2⟩
  rw [h810.1]
  apply congrArg (BitVec.ofInt 64)
  unfold evalQuorumAuth
  have hLen128 : (quorumInputOfMem mem0 req 128#64).req_len = 128 := rfl
  simp only [hLen128, ↓reduceIte]
  have hIteNest : ∀ {p : Prop} [Decidable p] {k : Int} (_ : k ≠ 0) {a b : Int},
      (if (if p then a else k) = 0 then b else (if p then a else k)) =
      (if p then (if a = 0 then b else a) else k) := by
    intro p _ k hk a b
    by_cases hp : p <;> simp [hp, hk]
  dsimp only [dec7, inp]
  rw [hIteNest (by decide : (-2 : Int) ≠ 0),
      hIteNest (by decide : (-3 : Int) ≠ 0),
      hIteNest (by decide : (-4 : Int) ≠ 0),
      hIteNest (by decide : (-5 : Int) ≠ 0),
      hIteNest (by decide : (-6 : Int) ≠ 0),
      hIteNest (by decide : (-7 : Int) ≠ 0)]
  simp only [↓reduceIte]

/-- **Universal `NobleMemSem` Refinement for `kernels/fleet/aspen_quorum_auth.nssa`**:
    For EVERY 4-tuple of 64-bit ABI arguments `(req, audit, reqLen, flags)` and EVERY arbitrary
    initial memory `mem0`, evaluating `aspenQuorumAuthMemProg` under `NobleMemSem.evalMemProgram`
    returns the EXACT `BitVec.ofInt 64 (evalQuorumAuth (quorumInputOfMem mem0 req reqLen))`
    and preserves ALL caller memory outside the 32-byte audit buffer `[audit, audit + 32)`. -/
theorem aspen_quorum_auth_nssa_refines_model
    (req audit reqLen flags : BitVec 64) (mem0 : Mem) :
    let inp := quorumInputOfMem mem0 req reqLen
    let res := evalMemProgram aspenQuorumAuthMemProg [req, audit, reqLen, flags] mem0
    res.retVal = BitVec.ofInt 64 (evalQuorumAuth inp) ∧
    memFramePreserved mem0 res.mem [(audit, 32#64)] := by
  dsimp only [evalMemProgram]
  have hSplit : aspenQuorumAuthMemProg.stmts =
      [ .bin 5 .eq (.var 2) (.imm 128#64),
        .iteMulti [240, 241, 242, 243] (.var 5)
          (quorumLoadHeaderStmts ++ quorumSteps2to7Stmts ++ quorumStep8Stmts ++
            quorumStep9Stmts ++ quorumStep10Stmts)
          [.var 206, .var 102, .var 103, .var 207]
          []
          [.imm (BitVec.ofInt 64 (-1)), .imm 0#64, .imm 0#64, .imm 0#64] ] ++
      [ .bufStore (.var 1) (.imm 0#64) (.var 240),
        .bufStore (.var 1) (.imm 1#64) (.var 241),
        .bufStore (.var 1) (.imm 2#64) (.var 242),
        .bufStore (.var 1) (.imm 3#64) (.var 243) ] := rfl
  change lookupMemEnv (evalMemStmts { env := initMemEnv [req, audit, reqLen, flags], mem := mem0 }
      aspenQuorumAuthMemProg.stmts).env 240 =
      BitVec.ofInt 64 (evalQuorumAuth (quorumInputOfMem mem0 req reqLen)) ∧
    memFramePreserved mem0
      (evalMemStmts { env := initMemEnv [req, audit, reqLen, flags], mem := mem0 }
        aspenQuorumAuthMemProg.stmts).mem [(audit, 32#64)]
  rw [hSplit, evalMemStmts_append]
  have hCore :
      let stCore := evalMemStmts { env := initMemEnv [req, audit, reqLen, flags], mem := mem0 }
        [ .bin 5 .eq (.var 2) (.imm 128#64),
          .iteMulti [240, 241, 242, 243] (.var 5)
            (quorumLoadHeaderStmts ++ quorumSteps2to7Stmts ++ quorumStep8Stmts ++
              quorumStep9Stmts ++ quorumStep10Stmts)
            [.var 206, .var 102, .var 103, .var 207]
            []
            [.imm (BitVec.ofInt 64 (-1)), .imm 0#64, .imm 0#64, .imm 0#64] ]
      stCore.mem = mem0 ∧
      lookupMemEnv stCore.env 1 = audit ∧
      lookupMemEnv stCore.env 240 = BitVec.ofInt 64 (evalQuorumAuth (quorumInputOfMem mem0 req reqLen)) := by
    rw [evalMemStmts_cons]
    have hBin : evalMemStmt { env := initMemEnv [req, audit, reqLen, flags], mem := mem0 }
        (.bin 5 .eq (.var 2) (.imm 128#64)) =
        { env := [(5, cond (reqLen == 128#64) 1#64 0#64), (0, req), (1, audit), (2, reqLen), (3, flags)],
          mem := mem0 } := rfl
    rw [hBin]
    have hLenEq : (reqLen == 128#64) = decide (reqLen.toInt = 128) :=
      bv64_beq_iff_toInt_small (n := 128) (by decide)
    rw [hLenEq]
    by_cases h128 : reqLen.toInt = 128
    · simp only [h128, decide_true, Bool.cond_true]
      have hP := evalMemStmts_iteMulti4_true_projs
        (st := { env := [(5, 1#64), (0, req), (1, audit), (2, reqLen), (3, flags)], mem := mem0 })
        (v0 := 240) (v1 := 241) (v2 := 242) (v3 := 243) (condOp := .var 5)
        (thenStmts := quorumLoadHeaderStmts ++ quorumSteps2to7Stmts ++ quorumStep8Stmts ++
          quorumStep9Stmts ++ quorumStep10Stmts)
        (t0 := .var 206) (t1 := .var 102) (t2 := .var 103) (t3 := .var 207)
        (elseStmts := [])
        (e0 := .imm (BitVec.ofInt 64 (-1))) (e1 := .imm 0#64) (e2 := .imm 0#64) (e3 := .imm 0#64)
        rfl rfl rfl rfl rfl rfl
      have hThen := eval_aspenQuorumAuth_then
        [(5, 1#64), (0, req), (1, audit), (2, reqLen), (3, flags)] mem0 req rfl
      rcases hThen with ⟨hThenRet, hThenMem⟩
      have hReqLenEq : reqLen = 128#64 := (bv64_toInt_eq_small (n := 128) (by decide)).mp h128
      refine ⟨hP.1.trans hThenMem, hP.2.1, ?_⟩
      rw [hP.2.2]
      dsimp only [evalMemOperand]
      rw [hThenRet, hReqLenEq]
    · simp only [h128, decide_false, Bool.cond_false]
      have hP := evalMemStmts_iteMulti4_false_projs
        (st := { env := [(5, 0#64), (0, req), (1, audit), (2, reqLen), (3, flags)], mem := mem0 })
        (v0 := 240) (v1 := 241) (v2 := 242) (v3 := 243) (condOp := .var 5)
        (thenStmts := quorumLoadHeaderStmts ++ quorumSteps2to7Stmts ++ quorumStep8Stmts ++
          quorumStep9Stmts ++ quorumStep10Stmts)
        (t0 := .var 206) (t1 := .var 102) (t2 := .var 103) (t3 := .var 207)
        (elseStmts := [])
        (e0 := .imm (BitVec.ofInt 64 (-1))) (e1 := .imm 0#64) (e2 := .imm 0#64) (e3 := .imm 0#64)
        rfl rfl rfl rfl rfl rfl
      refine ⟨hP.1, hP.2.1, ?_⟩
      rw [hP.2.2]
      dsimp only [evalMemOperand]
      unfold evalQuorumAuth quorumInputOfMem
      simp only [h128, ↓reduceIte]
  exact eval_audit4_stores _ mem0 240 241 242 243 audit _ hCore.1 hCore.2.1 hCore.2.2

private theorem evalQuorumAuth_bounds (inp : QuorumInput) :
    -20 ≤ evalQuorumAuth inp ∧ evalQuorumAuth inp ≤ 0 := by
  have hSlotBounds : ∀ (st : Int × UInt64) (s : SigSlot),
      (-20 ≤ st.1 ∧ st.1 ≤ 0) → (-20 ≤ (evalSlotStep st s).1 ∧ (evalSlotStep st s).1 ≤ 0) := by
    intro ⟨d, m⟩ s ⟨hlo, hhi⟩
    unfold evalSlotStep
    dsimp only
    by_cases h1 : d = 0
    · simp only [h1, ↓reduceIte]
      by_cases h2 : s.sig_verified = 1
      · simp only [h2, ↓reduceIte]
        by_cases h3 : s.shard_id ≤ 3
        · simp only [h3, ↓reduceIte]
          by_cases h4 : (m &&& ((1 : UInt64) <<< s.shard_id.toUInt64)) = 0 <;> simp [h4]
        · simp [h3]
      · simp [h2]
    · simp only [h1, ↓reduceIte]; exact ⟨hlo, hhi⟩
  have hSlots : -20 ≤ (evalSigSlots inp).1 ∧ (evalSigSlots inp).1 ≤ 0 := by
    unfold evalSigSlots
    dsimp only
    let s0 := if 0 < inp.sig_count.toNat then evalSlotStep (0, 0) inp.slot0 else (0, 0)
    let s1 := if 1 < inp.sig_count.toNat then evalSlotStep s0 inp.slot1 else s0
    let s2 := if 2 < inp.sig_count.toNat then evalSlotStep s1 inp.slot2 else s1
    have b0 : -20 ≤ s0.1 ∧ s0.1 ≤ 0 := by
      dsimp only [s0]; split
      · exact hSlotBounds (0, 0) inp.slot0 (by omega)
      · omega
    have b1 : -20 ≤ s1.1 ∧ s1.1 ≤ 0 := by
      dsimp only [s1]; split
      · exact hSlotBounds s0 inp.slot1 b0
      · exact b0
    have b2 : -20 ≤ s2.1 ∧ s2.1 ≤ 0 := by
      dsimp only [s2]; split
      · exact hSlotBounds s1 inp.slot2 b1
      · exact b1
    split
    · exact hSlotBounds s2 inp.slot3 b2
    · exact b2
  unfold evalQuorumAuth
  have hIte : ∀ {p : Prop} [Decidable p] {a b : Int},
      (-20 ≤ a ∧ a ≤ 0) → (-20 ≤ b ∧ b ≤ 0) →
      (-20 ≤ (if p then a else b) ∧ (if p then a else b) ≤ 0) := by
    intro p _ a b ha hb; by_cases hp : p <;> simp [hp, ha, hb]
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  dsimp only
  refine hIte ?_ hSlots
  refine hIte (hIte (by omega) (by omega)) ?_
  refine hIte (hIte (by omega) (by omega)) ?_
  refine hIte (hIte (by omega) (by omega)) ?_
  exact hIte (by omega) (by omega)

private theorem evalQuorumAuth_ofInt_eq_zero_imp (inp : QuorumInput)
    (hEq : BitVec.ofInt 64 (evalQuorumAuth inp) = 0#64) :
    evalQuorumAuth inp = 0 := by
  have ⟨hlo, hhi⟩ := evalQuorumAuth_bounds inp
  have hiff := ofInt64_eq_zero_iff_small hlo hhi
  rw [hEq, beq_self_eq_true] at hiff
  exact of_decide_eq_true hiff.symm

/-- TTL non-escalation law proved directly over `NobleMemSem.evalMemProgram aspenQuorumAuthMemProg`. -/
theorem aspen_quorum_auth_nssa_no_ttl_escalation
    (req audit reqLen flags : BitVec 64) (mem0 : Mem)
    (hAdmit : (evalMemProgram aspenQuorumAuthMemProg [req, audit, reqLen, flags] mem0).retVal = 0#64) :
    let inp := quorumInputOfMem mem0 req reqLen
    1 ≤ inp.approved_ttl ∧ inp.approved_ttl ≤ inp.requested_ttl ∧
    inp.approved_ttl ≤ inp.expires_at - inp.now ∧
    inp.requested_ttl ≤ inp.max_ttl ∧ inp.max_ttl ≤ 86400 := by
  have hRef := (aspen_quorum_auth_nssa_refines_model req audit reqLen flags mem0).1
  rw [hAdmit] at hRef
  exact quorum_admitted_no_ttl_escalation _ (evalQuorumAuth_ofInt_eq_zero_imp _ hRef.symm)

/-- Tier 2 2-of-4 distinct-shard quorum law proved directly over `NobleMemSem.evalMemProgram aspenQuorumAuthMemProg`. -/
theorem aspen_quorum_auth_nssa_tier2_requires_two_distinct_shards
    (req audit reqLen flags : BitVec 64) (mem0 : Mem)
    (hAdmit : (evalMemProgram aspenQuorumAuthMemProg [req, audit, reqLen, flags] mem0).retVal = 0#64)
    (hTier : (quorumInputOfMem mem0 req reqLen).action_tier = 2) :
    popcount4 (distinctShardMask (quorumInputOfMem mem0 req reqLen)) ≥ 2 := by
  have hRef := (aspen_quorum_auth_nssa_refines_model req audit reqLen flags mem0).1
  rw [hAdmit] at hRef
  exact quorum_tier2_requires_two_distinct_shards _ (evalQuorumAuth_ofInt_eq_zero_imp _ hRef.symm) hTier

/-- End-to-end cryptographic producer composition proved directly over `NobleMemSem.evalMemProgram aspenQuorumAuthMemProg`. -/
theorem aspen_quorum_auth_nssa_composed_with_verified_sig_producer
    (VerifyShardSig : UInt32 → Prop)
    (req audit reqLen flags : BitVec 64) (mem0 : Mem)
    (hBound : QuorumSlotsBound VerifyShardSig (quorumInputOfMem mem0 req reqLen))
    (hAdmit : (evalMemProgram aspenQuorumAuthMemProg [req, audit, reqLen, flags] mem0).retVal = 0#64) :
    let inp := quorumInputOfMem mem0 req reqLen
    (inp.action_tier = 0 → VerifyShardSig 0) ∧
    (inp.action_tier = 2 →
      ∃ s1 s2 : UInt32, s1 ≠ s2 ∧ s1 ≤ 3 ∧ s2 ≤ 3 ∧
        VerifyShardSig s1 ∧ VerifyShardSig s2) := by
  have hRef := (aspen_quorum_auth_nssa_refines_model req audit reqLen flags mem0).1
  rw [hAdmit] at hRef
  exact quorum_auth_composed_with_verified_sig_producer VerifyShardSig _ hBound
    (evalQuorumAuth_ofInt_eq_zero_imp _ hRef.symm)

/-- Read-only request-buffer non-interference for `aspen_quorum_auth.nssa` when disjoint from `%audit`. -/
theorem aspen_quorum_auth_nssa_req_untouched_when_disjoint
    (req audit reqLen flags : BitVec 64) (mem0 : Mem)
    (hwReq : noWrapB (req, 128#64) = true)
    (hwAudit : noWrapB (audit, 32#64) = true)
    (hDisj : rangesDisjointB (req, 128#64) (audit, 32#64) = true) :
    let res := evalMemProgram aspenQuorumAuthMemProg [req, audit, reqLen, flags] mem0
    ∀ addr : BitVec 64, inRange addr (req, 128#64) → res.mem addr = mem0 addr :=
  memFramePreserved_disjoint_req_untouched mem0 _ req audit 128#64
    (aspen_quorum_auth_nssa_refines_model req audit reqLen flags mem0).2 hwReq hwAudit hDisj

/-! ============================================================================
    SECTION 7: `kernels/fleet/mantle_seal_verify.nssa` → `NobleMemSem.MemProgram`
    ============================================================================ -/

private theorem bv64_zext_uint8_xor (a b : UInt8) :
    BitVec.zeroExtend 64 a.toBitVec ^^^ BitVec.zeroExtend 64 b.toBitVec =
    BitVec.zeroExtend 64 (a ^^^ b).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, UInt8.toBitVec_xor]
  by_cases h8 : i < 8
  · simp [hi, h8]
  · have ha : a.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have hb : b.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hi, ha, hb]

private theorem bv64_zext_uint8_or (a b : UInt8) :
    BitVec.zeroExtend 64 a.toBitVec ||| BitVec.zeroExtend 64 b.toBitVec =
    BitVec.zeroExtend 64 (a ||| b).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.zeroExtend, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, UInt8.toBitVec_or]
  by_cases h8 : i < 8
  · simp [hi, h8]
  · have ha : a.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    have hb : b.toBitVec.getLsbD i = false := BitVec.getLsbD_of_ge _ _ (by omega)
    simp [hi, ha, hb]

private theorem bv64_zext_uint8_eq (a b : UInt8) :
    (BitVec.zeroExtend 64 a.toBitVec == BitVec.zeroExtend 64 b.toBitVec) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h]
    cases hb : (BitVec.zeroExtend 64 a.toBitVec == BitVec.zeroExtend 64 b.toBitVec)
    · rfl
    · exfalso
      have heq := congrArg BitVec.toNat (eq_of_beq hb)
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at heq
      have ha : a.toBitVec.toNat < 256 := a.toBitVec.isLt
      have hb' : b.toBitVec.toNat < 256 := b.toBitVec.isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
      exact h (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))

private theorem bv64_zext_uint8_ult (a b : UInt8) :
    BitVec.ult (BitVec.zeroExtend 64 a.toBitVec) (BitVec.zeroExtend 64 b.toBitVec) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth, UInt8.lt_iff_toNat_lt, UInt8.toNat]
  have ha : a.toBitVec.toNat < 256 := a.toBitVec.isLt
  have hb : b.toBitVec.toNat < 256 := b.toBitVec.isLt
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem uint8_or_assoc (a b c : UInt8) : (a ||| b) ||| c = a ||| (b ||| c) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt8.toBitVec_or, BitVec.getLsbD_or, Bool.or_assoc]

private theorem uint8_or_zero (a : UInt8) : a ||| 0 = a := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

/-- Read `len` consecutive bytes starting at `base + start` from byte-addressed memory `mem`. -/
def readMemBytesFrom (mem : Mem) (base : BitVec 64) (start : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => mem (base + BitVec.ofNat 64 start) :: readMemBytesFrom mem base (start + 1) n

/-- Read `len` consecutive bytes starting at `base` from byte-addressed memory `mem`. -/
def readMemBytes (mem : Mem) (base : BitVec 64) (len : Nat) : List UInt8 :=
  readMemBytesFrom mem base 0 len

private theorem readMemBytesFrom_length (mem : Mem) (base : BitVec 64) (start n : Nat) :
    (readMemBytesFrom mem base start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => simp [readMemBytesFrom, ih]

private theorem readMemBytes_length (mem : Mem) (base : BitVec 64) (n : Nat) :
    (readMemBytes mem base n).length = n :=
  readMemBytesFrom_length mem base 0 n

/-- Extract the exact `MantleSealInput` descriptor from byte-addressed memory `mem0` at
    `[req, req + 512)` plus positional scalar arguments `reqLen` and `flags`.
    Caps `symlink_bytes` length at `min symLen 385` so any `symLen > 384` fails Step 6 (`-6`)
    identically to `mantle_seal_verify.nssa`, while every `symLen ≤ 384` yields the exact
    `symLen` bytes `[req + 128 .. req + 128 + symLen)`. -/
def mantleSealInputOfMem (mem0 : Mem) (req reqLen flags : BitVec 64) : MantleSealInput where
  req_len := reqLen.toInt
  builder_a := UInt64.ofBitVec (readU64 mem0 (req + 0#64))
  builder_b := UInt64.ofBitVec (readU64 mem0 (req + 8#64))
  nar_a := {
    w0 := UInt64.ofBitVec (readU64 mem0 (req + 16#64))
    w1 := UInt64.ofBitVec (readU64 mem0 (req + 24#64))
    w2 := UInt64.ofBitVec (readU64 mem0 (req + 32#64))
    w3 := UInt64.ofBitVec (readU64 mem0 (req + 40#64))
  }
  nar_b := {
    w0 := UInt64.ofBitVec (readU64 mem0 (req + 48#64))
    w1 := UInt64.ofBitVec (readU64 mem0 (req + 56#64))
    w2 := UInt64.ofBitVec (readU64 mem0 (req + 64#64))
    w3 := UInt64.ofBitVec (readU64 mem0 (req + 72#64))
  }
  uki_pcr_verified := UInt64.ofBitVec (readU64 mem0 (req + 80#64))
  closure_has_nix_binary := UInt64.ofBitVec (readU64 mem0 (req + 88#64))
  sig_verified := UInt64.ofBitVec (readU64 mem0 (req + 104#64))
  reserved0 := UInt64.ofBitVec (readU64 mem0 (req + 112#64))
  reserved1 := UInt64.ofBitVec (readU64 mem0 (req + 120#64))
  symlink_bytes := readMemBytes mem0 (req + 128#64) (min (readU64 mem0 (req + 96#64)).toNat 385)
  flags := UInt64.ofBitVec flags

/-- Flag precomputation statements of `kernels/fleet/mantle_seal_verify.nssa` (lines 98-105). -/
def mantleFlagPreStmts : List MemStmt :=
  emitUle 10 11 12 (.var 3) (.imm 3#64) ++
  [ .bin 13 .and (.var 3) (.imm 1#64),
    .bin 14 .and (.var 3) (.imm 2#64),
    .bin 15 .eq (.var 13) (.imm 0#64),
    .bin 16 .eq (.var 14) (.imm 0#64),
    .bin 17 .and (.var 3) (.imm 3#64),
    .bin 18 .xor (.imm 3#64) (.var 17) ]

/-- Header loads & CT XOR/OR digest diff of `kernels/fleet/mantle_seal_verify.nssa` (lines 117-144). -/
def mantleLoadHeaderStmts : List MemStmt :=
  [ .bufLoad 20 (.var 0) (.imm 0#64),
    .bufLoad 21 (.var 0) (.imm 1#64),
    .bufLoad 22 (.var 0) (.imm 2#64),
    .bufLoad 23 (.var 0) (.imm 3#64),
    .bufLoad 24 (.var 0) (.imm 4#64),
    .bufLoad 25 (.var 0) (.imm 5#64),
    .bufLoad 26 (.var 0) (.imm 6#64),
    .bufLoad 27 (.var 0) (.imm 7#64),
    .bufLoad 28 (.var 0) (.imm 8#64),
    .bufLoad 29 (.var 0) (.imm 9#64),
    .bufLoad 30 (.var 0) (.imm 10#64),
    .bufLoad 31 (.var 0) (.imm 11#64),
    .bufLoad 32 (.var 0) (.imm 12#64),
    .bufLoad 33 (.var 0) (.imm 13#64),
    .bufLoad 34 (.var 0) (.imm 14#64),
    .bufLoad 35 (.var 0) (.imm 15#64),
    .bin 36 .xor (.var 22) (.var 26),
    .bin 37 .xor (.var 23) (.var 27),
    .bin 38 .xor (.var 24) (.var 28),
    .bin 39 .xor (.var 25) (.var 29),
    .bin 40 .or (.var 36) (.var 37),
    .bin 41 .or (.var 38) (.var 39),
    .bin 42 .or (.var 40) (.var 41) ]

/-- Symlink byte scanner loop body of `kernels/fleet/mantle_seal_verify.nssa` (lines 187-216).
    Loop var `100 = %i`, accumulators `101 = %scan_err`, `102 = %err_off`, `103 = %prev`,
    yields `[130, 131, 132]`. -/
def mantleScanLoopBody : List MemStmt :=
  [ .bin 104 .eq (.var 101) (.imm 0#64),
    .iteMulti [130, 131, 132] (.var 104)
      ([ .bin 105 .add (.imm 128#64) (.var 100),
         .bin 106 .and (.var 105) (.imm 511#64),
         .bufLoadU8 107 (.var 0) (.var 106) ] ++
        emitUlt 108 109 110 (.var 107) (.imm 32#64) ++
        [ .bin 111 .eq (.var 107) (.imm 127#64),
          .bin 112 .or (.var 110) (.var 111),
          .iteMulti [128, 129] (.var 112)
            [] [.imm (BitVec.ofInt 64 (-9)), .var 100]
            [ .bin 113 .eq (.var 103) (.imm 46#64),
              .bin 114 .eq (.var 107) (.imm 46#64),
              .bin 115 .and (.var 113) (.var 114),
              .iteMulti [126, 127] (.var 115)
                [ .bin 116 .sub (.var 100) (.imm 1#64) ]
                [.imm (BitVec.ofInt 64 (-10)), .var 116]
                [] [.var 101, .var 102] ]
            [.var 126, .var 127] ])
      [.var 128, .var 129, .var 107]
      [] [.var 101, .var 102, .var 103] ]

/-- Exact `/dev/null` 9-byte CT XOR/OR check of `kernels/fleet/mantle_seal_verify.nssa` (lines 223-262). -/
def mantleDevNullStmts : List MemStmt :=
  [ .bufLoadU8 140 (.var 0) (.imm 128#64),
    .bufLoadU8 141 (.var 0) (.imm 129#64),
    .bufLoadU8 142 (.var 0) (.imm 130#64),
    .bufLoadU8 143 (.var 0) (.imm 131#64),
    .bufLoadU8 144 (.var 0) (.imm 132#64),
    .bufLoadU8 145 (.var 0) (.imm 133#64),
    .bufLoadU8 146 (.var 0) (.imm 134#64),
    .bufLoadU8 147 (.var 0) (.imm 135#64),
    .bufLoadU8 148 (.var 0) (.imm 136#64),
    .bin 150 .xor (.var 140) (.imm 47#64),
    .bin 151 .xor (.var 141) (.imm 100#64),
    .bin 152 .xor (.var 142) (.imm 101#64),
    .bin 153 .xor (.var 143) (.imm 118#64),
    .bin 154 .xor (.var 144) (.imm 47#64),
    .bin 155 .xor (.var 145) (.imm 110#64),
    .bin 156 .xor (.var 146) (.imm 117#64),
    .bin 157 .xor (.var 147) (.imm 108#64),
    .bin 158 .xor (.var 148) (.imm 108#64),
    .bin 160 .or (.var 150) (.var 151),
    .bin 161 .or (.var 152) (.var 153),
    .bin 162 .or (.var 154) (.var 155),
    .bin 163 .or (.var 156) (.var 157),
    .bin 164 .or (.var 160) (.var 161),
    .bin 165 .or (.var 162) (.var 163),
    .bin 166 .or (.var 164) (.var 165),
    .bin 167 .or (.var 166) (.var 158),
    .bin 168 .eq (.var 167) (.imm 0#64),
    .iteMulti [170, 171, 172] (.var 168)
      [] [.imm 0#64, .imm 0#64, .imm 1#64]
      [] [.imm (BitVec.ofInt 64 (-11)), .imm 0#64, .imm 0#64] ]

/-- Exact `/nix/store/<entry>` prefix + entry-start check of `kernels/fleet/mantle_seal_verify.nssa` (lines 269-320). -/
def mantleNixStoreStmts : List MemStmt :=
  [ .bufLoadU8 180 (.var 0) (.imm 128#64),
    .bufLoadU8 181 (.var 0) (.imm 129#64),
    .bufLoadU8 182 (.var 0) (.imm 130#64),
    .bufLoadU8 183 (.var 0) (.imm 131#64),
    .bufLoadU8 184 (.var 0) (.imm 132#64),
    .bufLoadU8 185 (.var 0) (.imm 133#64),
    .bufLoadU8 186 (.var 0) (.imm 134#64),
    .bufLoadU8 187 (.var 0) (.imm 135#64),
    .bufLoadU8 188 (.var 0) (.imm 136#64),
    .bufLoadU8 189 (.var 0) (.imm 137#64),
    .bufLoadU8 190 (.var 0) (.imm 138#64),
    .bin 191 .xor (.var 180) (.imm 47#64),
    .bin 192 .xor (.var 181) (.imm 110#64),
    .bin 193 .xor (.var 182) (.imm 105#64),
    .bin 194 .xor (.var 183) (.imm 120#64),
    .bin 195 .xor (.var 184) (.imm 47#64),
    .bin 196 .xor (.var 185) (.imm 115#64),
    .bin 197 .xor (.var 186) (.imm 116#64),
    .bin 198 .xor (.var 187) (.imm 111#64),
    .bin 199 .xor (.var 188) (.imm 114#64),
    .bin 200 .xor (.var 189) (.imm 101#64),
    .bin 201 .xor (.var 190) (.imm 47#64),
    .bin 202 .or (.var 191) (.var 192),
    .bin 203 .or (.var 193) (.var 194),
    .bin 204 .or (.var 195) (.var 196),
    .bin 205 .or (.var 197) (.var 198),
    .bin 206 .or (.var 199) (.var 200),
    .bin 207 .or (.var 202) (.var 203),
    .bin 208 .or (.var 204) (.var 205),
    .bin 209 .or (.var 206) (.var 201),
    .bin 210 .or (.var 207) (.var 208),
    .bin 211 .or (.var 210) (.var 209),
    .bin 212 .eq (.var 211) (.imm 0#64),
    .bufLoadU8 213 (.var 0) (.imm 139#64),
    .bin 214 .eq (.var 213) (.imm 47#64),
    .bin 215 .eq (.var 213) (.imm 46#64),
    .bin 216 .or (.var 214) (.var 215),
    .bin 217 .eq (.var 216) (.imm 0#64),
    .bin 218 .and (.var 212) (.var 217),
    .iteMulti [220, 221, 222] (.var 218)
      [] [.imm 0#64, .imm 0#64, .imm 2#64]
      [] [.imm (BitVec.ofInt 64 (-11)), .imm 0#64, .imm 0#64] ]

/-- Step 9 symlink policy check of `kernels/fleet/mantle_seal_verify.nssa` (lines 181-336),
    yielding `[240 = decision, 241 = diff_out, 242 = sym_class]`. -/
def mantleSymlinkPolicyStmts : List MemStmt :=
  [ .bin 230 .ne (.var 32) (.imm 0#64),
    .iteMulti [240, 241, 242] (.var 230)
      [ .forLoop 100 (.var 32) [(101, .imm 0#64), (102, .imm 0#64), (103, .imm 0#64)]
          mantleScanLoopBody [.var 130, .var 131, .var 132] [231, 232, 233] 384,
        .bin 234 .eq (.var 231) (.imm 0#64),
        .iteMulti [238, 239, 243] (.var 234)
          [ .bin 235 .eq (.var 32) (.imm 9#64),
            .iteMulti [236, 237, 244] (.var 235)
              mantleDevNullStmts
              [.var 170, .var 171, .var 172]
              (emitUle 245 246 247 (.imm 12#64) (.var 32) ++
                [ .iteMulti [248, 249, 250] (.var 247)
                    mantleNixStoreStmts
                    [.var 220, .var 221, .var 222]
                    [] [.imm (BitVec.ofInt 64 (-11)), .imm 0#64, .imm 0#64] ])
              [.var 248, .var 249, .var 250] ]
          [.var 236, .var 237, .var 244]
          [] [.var 231, .var 232, .imm 0#64] ]
      [.var 238, .var 239, .var 243]
      [] [.imm 0#64, .imm 0#64, .imm 0#64] ]

/-- Steps 2..9 checks of `kernels/fleet/mantle_seal_verify.nssa` (lines 146-364),
    yielding `[290 = decision, 291 = diff_out, 292 = sym_class]`. -/
def mantleChecksStmts : List MemStmt :=
  [ .bin 50 .ne (.var 20) (.imm 0#64),
    .bin 51 .ne (.var 21) (.imm 0#64),
    .bin 52 .ne (.var 20) (.var 21),
    .bin 53 .and (.var 51) (.var 52),
    .bin 54 .eq (.var 16) (.imm 0#64),
    .bin 55 .or (.var 54) (.var 53),
    .bin 56 .and (.var 50) (.var 55),
    .iteMulti [290, 291, 292] (.var 56)
      [ .bin 57 .eq (.var 42) (.imm 0#64),
        .bin 58 .or (.var 54) (.var 57),
        .iteMulti [286, 287, 288] (.var 58)
          [ .bin 59 .eq (.var 30) (.imm 1#64),
            .iteMulti [282, 283, 284] (.var 59)
              [ .bin 60 .eq (.var 15) (.imm 0#64),
                .bin 61 .eq (.var 31) (.imm 0#64),
                .bin 62 .or (.var 60) (.var 61),
                .iteMulti [278, 279, 280] (.var 62)
                  (emitUle 63 64 65 (.var 32) (.imm 384#64) ++
                    [ .iteMulti [274, 275, 276] (.var 65)
                        [ .bin 66 .eq (.var 33) (.imm 1#64),
                          .iteMulti [270, 271, 272] (.var 66)
                            [ .bin 67 .or (.var 34) (.var 35),
                              .bin 68 .eq (.var 67) (.imm 0#64),
                              .iteMulti [266, 267, 268] (.var 68)
                                mantleSymlinkPolicyStmts
                                [.var 240, .var 241, .var 242]
                                [] [.imm (BitVec.ofInt 64 (-8)), .var 67, .imm 0#64] ]
                            [.var 266, .var 267, .var 268]
                            [] [.imm (BitVec.ofInt 64 (-7)), .imm 0#64, .imm 0#64] ]
                        [.var 270, .var 271, .var 272]
                        [] [.imm (BitVec.ofInt 64 (-6)), .var 32, .imm 0#64] ])
                  [.var 274, .var 275, .var 276]
                  [] [.imm (BitVec.ofInt 64 (-5)), .var 31, .imm 0#64] ]
              [.var 278, .var 279, .var 280]
              [] [.imm (BitVec.ofInt 64 (-4)), .var 30, .imm 0#64] ]
          [.var 282, .var 283, .var 284]
          [] [.imm (BitVec.ofInt 64 (-3)), .var 42, .imm 0#64] ]
      [.var 286, .var 287, .var 288]
      [] [.imm (BitVec.ofInt 64 (-2)), .imm 0#64, .imm 0#64] ]

/-- Exact `NobleMemSem.MemProgram` representation of `mantle_seal_verify`
    (`kernels/fleet/mantle_seal_verify.nssa`).
    Positional args: `0 = %req`, `1 = %audit`, `2 = %req_len`, `3 = %flags`. -/
def mantleSealVerifyMemProg : MemProgram where
  stmts :=
    mantleFlagPreStmts ++
    [ .bin 5 .eq (.var 2) (.imm 512#64),
      .iteMulti [300, 301, 302, 303] (.var 5)
        [ .iteMulti [295, 296, 297, 298] (.var 12)
            (mantleLoadHeaderStmts ++ mantleChecksStmts)
            [.var 290, .var 291, .var 292, .var 18]
            [] [.imm (BitVec.ofInt 64 (-12)), .var 3, .imm 0#64, .imm 0#64] ]
        [.var 295, .var 296, .var 297, .var 298]
        [] [.imm (BitVec.ofInt 64 (-1)), .var 2, .imm 0#64, .var 18],
      .bufStore (.var 1) (.imm 0#64) (.var 300),
      .bufStore (.var 1) (.imm 1#64) (.var 301),
      .bufStore (.var 1) (.imm 2#64) (.var 302),
      .bufStore (.var 1) (.imm 3#64) (.var 303) ]
  ret := .var 300

private theorem eval_mantleScanLoop_sticky (env : MemEnv) (mem0 : Mem)
    (scanErr errOff prev : BitVec 64) (hNe : scanErr ≠ 0#64) (start len : Nat) :
    evalIterFrom
      (evalLoopBodyStep env 100 [101, 102, 103] mantleScanLoopBody [.var 130, .var 131, .var 132])
      start len ([scanErr, errOff, prev], mem0) =
    ([scanErr, errOff, prev], mem0) := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih =>
    simp only [evalIterFrom]
    have hStep : evalLoopBodyStep env 100 [101, 102, 103] mantleScanLoopBody
        [.var 130, .var 131, .var 132] (BitVec.ofNat 64 start) ([scanErr, errOff, prev], mem0) =
        ([scanErr, errOff, prev], mem0) := by
      dsimp only [evalLoopBodyStep, mantleScanLoopBody, evalMemStmts, evalMemStmt,
        evalMemOperand, lookupMemEnv, evalMemBinOp, bindMany]
      have hBeqFalse : (scanErr == 0#64) = false := beq_false_of_ne hNe
      have h0ne : (0#64 != 0#64) = false := rfl
      rw [hBeqFalse]
      dsimp only [Bool.cond_false]
      rw [h0ne, condMem_false]
      have hElseOps : evalOperands ((104, 0#64) :: (100, BitVec.ofNat 64 start) ::
          (101, scanErr) :: (102, errOff) :: (103, prev) :: env)
          [.var 101, .var 102, .var 103] = [scanErr, errOff, prev] := rfl
      rw [hElseOps, condVals_false_3]
      rfl
    rw [hStep]
    exact ih (start + 1)

private theorem scanSymlinkLoop_bounds (bs : List UInt8) (prev : UInt8) :
    -20 ≤ scanSymlinkLoop bs prev ∧ scanSymlinkLoop bs prev ≤ 0 := by
  induction bs generalizing prev with
  | nil => unfold scanSymlinkLoop; omega
  | cons ch rest ih =>
    unfold scanSymlinkLoop
    split
    · omega
    · split
      · omega
      · exact ih ch

private theorem eval_mantleScanLoop_step (env : MemEnv) (mem0 : Mem) (req : BitVec 64)
    (hReq : lookupMemEnv env 0 = req)
    (start : Nat) (hStart : start < 384)
    (errOff : BitVec 64) (prevByte : UInt8) :
    let chByte : UInt8 := mem0 ((req + 128#64) + BitVec.ofNat 64 start)
    evalLoopBodyStep env 100 [101, 102, 103] mantleScanLoopBody [.var 130, .var 131, .var 132]
      (BitVec.ofNat 64 start) ([0#64, errOff, BitVec.zeroExtend 64 prevByte.toBitVec], mem0) =
    ([if chByte < 32 ∨ chByte = 127 then BitVec.ofInt 64 (-9)
      else if prevByte = 46 ∧ chByte = 46 then BitVec.ofInt 64 (-10)
      else 0#64,
      if chByte < 32 ∨ chByte = 127 then BitVec.ofNat 64 start
      else if prevByte = 46 ∧ chByte = 46 then BitVec.ofNat 64 start - 1#64
      else errOff,
      BitVec.zeroExtend 64 chByte.toBitVec], mem0) := by
  have hPosMask : ((128#64 + BitVec.ofNat 64 start) &&& 511#64) = 128#64 + BitVec.ofNat 64 start := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hlt : 128 + start < 512 := by omega
    have hmod1 : start % 2 ^ 64 = start := Nat.mod_eq_of_lt (by omega)
    have hmod2 : (128 + start) % 2 ^ 64 = 128 + start := Nat.mod_eq_of_lt (by omega)
    rw [hmod1, hmod2]
    have hand := Nat.and_two_pow_sub_one_eq_mod (128 + start) 9
    have h511 : 2 ^ 9 - 1 = 511 := rfl
    have h512 : 2 ^ 9 = 512 := rfl
    rw [h511, h512, Nat.mod_eq_of_lt hlt] at hand
    exact hand
  have hAddr : req + (128#64 + BitVec.ofNat 64 start) = (req + 128#64) + BitVec.ofNat 64 start :=
    (BitVec.add_assoc req 128#64 (BitVec.ofNat 64 start)).symm
  let chByte : UInt8 := mem0 ((req + 128#64) + BitVec.ofNat 64 start)
  dsimp only [evalLoopBodyStep, mantleScanLoopBody, emitUlt, List.cons_append, List.nil_append,
    evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv, evalMemBinOp, evalOperands,
    condVals, bindMany]
  simp only [hReq, hPosMask, hAddr, condMem_same, bv64_slt_xor_signBit,
    cond_one_zero_or, cond_one_zero_and, cond_one_zero_ne_zero]
  have hCtrl : BitVec.ult (readU8Zext64 mem0 ((req + 128#64) + BitVec.ofNat 64 start)) 32#64 =
      decide (chByte < 32) := bv64_zext_uint8_ult chByte 32
  have hDel : (readU8Zext64 mem0 ((req + 128#64) + BitVec.ofNat 64 start) == 127#64) =
      decide (chByte = 127) := bv64_zext_uint8_eq chByte 127
  have hPDot : (BitVec.zeroExtend 64 prevByte.toBitVec == 46#64) = decide (prevByte = 46) :=
    bv64_zext_uint8_eq prevByte 46
  have hCDot : (readU8Zext64 mem0 ((req + 128#64) + BitVec.ofNat 64 start) == 46#64) =
      decide (chByte = 46) := bv64_zext_uint8_eq chByte 46
  have h0eq : (0#64 == 0#64) = true := rfl
  rw [h0eq, hCtrl, hDel, hPDot, hCDot]
  change ([bif true then _ else _, bif true then _ else _, bif true then _ else _], mem0) =
    ([if chByte < 32 ∨ chByte = 127 then BitVec.ofInt 64 (-9)
      else if prevByte = 46 ∧ chByte = 46 then BitVec.ofInt 64 (-10)
      else 0#64,
      if chByte < 32 ∨ chByte = 127 then BitVec.ofNat 64 start
      else if prevByte = 46 ∧ chByte = 46 then BitVec.ofNat 64 start - 1#64
      else errOff,
      BitVec.zeroExtend 64 chByte.toBitVec], mem0)
  by_cases hForb : chByte < 32 ∨ chByte = 127
  · have hOrT : (decide (chByte < 32) || decide (chByte = 127)) = true := by
      rcases hForb with h1 | h2
      · simp only [decide_eq_true h1, Bool.true_or]
      · simp only [decide_eq_true h2, Bool.or_true]
    simp only [hOrT, eq_true hForb, Bool.cond_true, ↓reduceIte]
    rfl
  · have hNot1 : ¬ (chByte < 32) := fun h => hForb (Or.inl h)
    have hNot2 : chByte ≠ 127 := fun h => hForb (Or.inr h)
    simp only [decide_eq_false hNot1, decide_eq_false hNot2, Bool.or_false, Bool.cond_false,
      Bool.cond_true, eq_false hForb, ↓reduceIte]
    by_cases hTrav : prevByte = 46 ∧ chByte = 46
    · simp only [decide_eq_true hTrav.1, decide_eq_true hTrav.2, Bool.and_true, Bool.cond_true,
        eq_true hTrav, ↓reduceIte]
      rfl
    · have hAndF : (decide (prevByte = 46) && decide (chByte = 46)) = false := by
        by_cases a1 : prevByte = 46
        · have a2 : chByte ≠ 46 := fun a2 => hTrav ⟨a1, a2⟩
          simp only [decide_eq_true a1, decide_eq_false a2, Bool.and_false]
        · simp only [decide_eq_false a1, Bool.false_and]
      simp only [hAndF, Bool.cond_false, eq_false hTrav, ↓reduceIte]
      rfl

private theorem eval_mantleScanLoop_abstract
    (f : BitVec 64 → List (BitVec 64) × Mem → List (BitVec 64) × Mem)
    (mem0 : Mem) (req : BitVec 64)
    (hStep : ∀ (start : Nat) (_ : start < 384) (errOff : BitVec 64) (prevByte : UInt8),
      let chByte : UInt8 := mem0 ((req + 128#64) + BitVec.ofNat 64 start)
      f (BitVec.ofNat 64 start) ([0#64, errOff, BitVec.zeroExtend 64 prevByte.toBitVec], mem0) =
      ([if chByte < 32 ∨ chByte = 127 then BitVec.ofInt 64 (-9)
        else if prevByte = 46 ∧ chByte = 46 then BitVec.ofInt 64 (-10)
        else 0#64,
        if chByte < 32 ∨ chByte = 127 then BitVec.ofNat 64 start
        else if prevByte = 46 ∧ chByte = 46 then BitVec.ofNat 64 start - 1#64
        else errOff,
        BitVec.zeroExtend 64 chByte.toBitVec], mem0))
    (hSticky : ∀ (scanErr errOff prev : BitVec 64), scanErr ≠ 0#64 → ∀ (start len : Nat),
      evalIterFrom f start len ([scanErr, errOff, prev], mem0) = ([scanErr, errOff, prev], mem0))
    (hNe9 : BitVec.ofInt 64 (-9) ≠ 0#64)
    (hNe10 : BitVec.ofInt 64 (-10) ≠ 0#64)
    (start len : Nat) (hBound : start + len ≤ 384)
    (errOff : BitVec 64) (prevByte : UInt8) :
    ∃ off' prev',
      evalIterFrom f start len ([0#64, errOff, BitVec.zeroExtend 64 prevByte.toBitVec], mem0) =
      ([BitVec.ofInt 64 (scanSymlinkLoop (readMemBytesFrom mem0 (req + 128#64) start len) prevByte),
        off', prev'], mem0) := by
  induction len generalizing start errOff prevByte with
  | zero =>
    exact ⟨errOff, BitVec.zeroExtend 64 prevByte.toBitVec, rfl⟩
  | succ len ih =>
    simp only [evalIterFrom, readMemBytesFrom]
    rw [hStep start (by omega) errOff prevByte]
    unfold scanSymlinkLoop
    by_cases hForb : mem0 ((req + 128#64) + BitVec.ofNat 64 start) < 32 ∨
        mem0 ((req + 128#64) + BitVec.ofNat 64 start) = 127
    · simp only [eq_true hForb, ↓reduceIte]
      rw [hSticky (BitVec.ofInt 64 (-9)) _ _ hNe9]
      exact ⟨_, _, rfl⟩
    · simp only [eq_false hForb, ↓reduceIte]
      by_cases hTrav : prevByte = 46 ∧ mem0 ((req + 128#64) + BitVec.ofNat 64 start) = 46
      · simp only [eq_true hTrav, ↓reduceIte]
        rw [hSticky (BitVec.ofInt 64 (-10)) _ _ hNe10]
        exact ⟨_, _, rfl⟩
      · simp only [eq_false hTrav, ↓reduceIte]
        exact ih (start + 1) (by omega) errOff (mem0 ((req + 128#64) + BitVec.ofNat 64 start))

private theorem eval_mantleScanLoop_from (env : MemEnv) (mem0 : Mem) (req : BitVec 64)
    (hReq : lookupMemEnv env 0 = req)
    (start len : Nat) (hBound : start + len ≤ 384)
    (errOff : BitVec 64) (prevByte : UInt8) :
    let res := evalIterFrom
      (evalLoopBodyStep env 100 [101, 102, 103] mantleScanLoopBody [.var 130, .var 131, .var 132])
      start len ([0#64, errOff, BitVec.zeroExtend 64 prevByte.toBitVec], mem0)
    ∃ off' prev',
      res = ([BitVec.ofInt 64 (scanSymlinkLoop (readMemBytesFrom mem0 (req + 128#64) start len) prevByte),
              off', prev'], mem0) :=
  eval_mantleScanLoop_abstract
    (evalLoopBodyStep env 100 [101, 102, 103] mantleScanLoopBody [.var 130, .var 131, .var 132])
    mem0 req
    (fun s hs eo pb => eval_mantleScanLoop_step env mem0 req hReq s hs eo pb)
    (fun sc eo pr hne s l => eval_mantleScanLoop_sticky env mem0 sc eo pr hne s l)
    (ofInt64_ne_zero_of_neg_small (d := -9) (by omega) (by omega))
    (ofInt64_ne_zero_of_neg_small (d := -10) (by omega) (by omega))
    start len hBound errOff prevByte

private theorem eval_mantleDevNullStmts (env : MemEnv) (mem0 : Mem) (req : BitVec 64)
    (hReq : lookupMemEnv env 0 = req) :
    let fin := evalMemStmts { env := env, mem := mem0 } mantleDevNullStmts
    lookupMemEnv fin.env 170 =
      BitVec.ofInt 64 (if ctBytesDiff (readMemBytes mem0 (req + 128#64) 9) devNullBytes = 0 then 0 else -11) ∧
    fin.mem = mem0 := by
  dsimp only [mantleDevNullStmts, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
    evalMemBinOp, evalOperands, condVals, bindMany]
  simp only [hReq, condMem_same, cond_one_zero_ne_zero]
  refine ⟨?_, trivial⟩
  have ha : ∀ k : Nat, req + BitVec.ofNat 64 (128 + k) = (req + 128#64) + BitVec.ofNat 64 k := by
    intro k
    have hsum : BitVec.ofNat 64 (128 + k) = 128#64 + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hsum, BitVec.add_assoc]
  have h0 : req + 128#64 = (req + 128#64) + BitVec.ofNat 64 0 := by simp
  have h1 := ha 1; have h2 := ha 2; have h3 := ha 3; have h4 := ha 4
  have h5 := ha 5; have h6 := ha 6; have h7 := ha 7; have h8 := ha 8
  dsimp only [readU8Zext64]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
  have hc47 : (47#64 : BitVec 64) = BitVec.zeroExtend 64 (47 : UInt8).toBitVec := rfl
  have hc100 : (100#64 : BitVec 64) = BitVec.zeroExtend 64 (100 : UInt8).toBitVec := rfl
  have hc101 : (101#64 : BitVec 64) = BitVec.zeroExtend 64 (101 : UInt8).toBitVec := rfl
  have hc118 : (118#64 : BitVec 64) = BitVec.zeroExtend 64 (118 : UInt8).toBitVec := rfl
  have hc110 : (110#64 : BitVec 64) = BitVec.zeroExtend 64 (110 : UInt8).toBitVec := rfl
  have hc117 : (117#64 : BitVec 64) = BitVec.zeroExtend 64 (117 : UInt8).toBitVec := rfl
  have hc108 : (108#64 : BitVec 64) = BitVec.zeroExtend 64 (108 : UInt8).toBitVec := rfl
  have hEqZero : ∀ u : UInt8, (BitVec.zeroExtend 64 u.toBitVec == 0#64) = decide (u = 0) :=
    fun u => bv64_zext_uint8_eq u 0
  rw [hc47, hc100, hc101, hc118, hc110, hc117, hc108]
  simp only [bv64_zext_uint8_xor, bv64_zext_uint8_or]
  rw [hEqZero]
  have hDiffEq :
      ((((mem0 ((req + 128#64) + 0#64) ^^^ 47 ||| mem0 ((req + 128#64) + 1#64) ^^^ 100) |||
         (mem0 ((req + 128#64) + 2#64) ^^^ 101 ||| mem0 ((req + 128#64) + 3#64) ^^^ 118)) |||
        ((mem0 ((req + 128#64) + 4#64) ^^^ 47 ||| mem0 ((req + 128#64) + 5#64) ^^^ 110) |||
         (mem0 ((req + 128#64) + 6#64) ^^^ 117 ||| mem0 ((req + 128#64) + 7#64) ^^^ 108))) |||
       mem0 ((req + 128#64) + 8#64) ^^^ 108) =
      ctBytesDiff (readMemBytes mem0 (req + 128#64) 9) devNullBytes := by
    dsimp only [readMemBytes, readMemBytesFrom, devNullBytes, ctBytesDiff]
    simp only [uint8_or_assoc, uint8_or_zero]
  rw [hDiffEq]
  by_cases h : ctBytesDiff (readMemBytes mem0 (req + 128#64) 9) devNullBytes = 0 <;> simp [h]

private theorem eval_mantleNixStoreStmts (env : MemEnv) (mem0 : Mem) (req : BitVec 64)
    (hReq : lookupMemEnv env 0 = req)
    (len : Nat) (hGe12 : 12 ≤ len) :
    let bs := readMemBytes mem0 (req + 128#64) len
    let fin := evalMemStmts { env := env, mem := mem0 } mantleNixStoreStmts
    lookupMemEnv fin.env 220 =
      BitVec.ofInt 64 (if ctBytesDiff (bs.take 11) nixStorePrefixBytes = 0 then
        if storeEntryStartOk bs = true then 0 else -11 else -11) ∧
    fin.mem = mem0 := by
  dsimp only [mantleNixStoreStmts, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
    evalMemBinOp, evalOperands, condVals, bindMany]
  simp only [hReq, condMem_same, cond_one_zero_and, cond_one_zero_or, cond_one_zero_ne_zero]
  refine ⟨?_, trivial⟩
  have ha : ∀ k : Nat, req + BitVec.ofNat 64 (128 + k) = (req + 128#64) + BitVec.ofNat 64 k := by
    intro k
    have hsum : BitVec.ofNat 64 (128 + k) = 128#64 + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [hsum, BitVec.add_assoc]
  have h0 : req + 128#64 = (req + 128#64) + BitVec.ofNat 64 0 := by simp
  have h1 := ha 1; have h2 := ha 2; have h3 := ha 3; have h4 := ha 4
  have h5 := ha 5; have h6 := ha 6; have h7 := ha 7; have h8 := ha 8
  have h9 := ha 9; have h10 := ha 10; have h11 := ha 11
  dsimp only [readU8Zext64]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  have hc46 : (46#64 : BitVec 64) = BitVec.zeroExtend 64 (46 : UInt8).toBitVec := rfl
  have hc47 : (47#64 : BitVec 64) = BitVec.zeroExtend 64 (47 : UInt8).toBitVec := rfl
  have hc110 : (110#64 : BitVec 64) = BitVec.zeroExtend 64 (110 : UInt8).toBitVec := rfl
  have hc105 : (105#64 : BitVec 64) = BitVec.zeroExtend 64 (105 : UInt8).toBitVec := rfl
  have hc120 : (120#64 : BitVec 64) = BitVec.zeroExtend 64 (120 : UInt8).toBitVec := rfl
  have hc115 : (115#64 : BitVec 64) = BitVec.zeroExtend 64 (115 : UInt8).toBitVec := rfl
  have hc116 : (116#64 : BitVec 64) = BitVec.zeroExtend 64 (116 : UInt8).toBitVec := rfl
  have hc111 : (111#64 : BitVec 64) = BitVec.zeroExtend 64 (111 : UInt8).toBitVec := rfl
  have hc114 : (114#64 : BitVec 64) = BitVec.zeroExtend 64 (114 : UInt8).toBitVec := rfl
  have hc101 : (101#64 : BitVec 64) = BitVec.zeroExtend 64 (101 : UInt8).toBitVec := rfl
  have hc0 : (0#64 : BitVec 64) = BitVec.zeroExtend 64 (0 : UInt8).toBitVec := rfl
  rw [hc46, hc47, hc110, hc105, hc120, hc115, hc116, hc111, hc114, hc101]
  simp only [bv64_zext_uint8_xor, bv64_zext_uint8_or, bv64_zext_uint8_eq]
  have hLenSplit : ∃ r, len = r + 12 := ⟨len - 12, by omega⟩
  rcases hLenSplit with ⟨r, rfl⟩
  have hTake11 : (readMemBytes mem0 (req + 128#64) (r + 12)).take 11 =
      [mem0 ((req + 128#64) + 0#64), mem0 ((req + 128#64) + 1#64),
       mem0 ((req + 128#64) + 2#64), mem0 ((req + 128#64) + 3#64),
       mem0 ((req + 128#64) + 4#64), mem0 ((req + 128#64) + 5#64),
       mem0 ((req + 128#64) + 6#64), mem0 ((req + 128#64) + 7#64),
       mem0 ((req + 128#64) + 8#64), mem0 ((req + 128#64) + 9#64),
       mem0 ((req + 128#64) + 10#64)] := rfl
  have hStartOk : storeEntryStartOk (readMemBytes mem0 (req + 128#64) (r + 12)) =
      (decide (mem0 ((req + 128#64) + 11#64) ≠ 47) &&
       decide (mem0 ((req + 128#64) + 11#64) ≠ 46)) := rfl
  have hDiffEq :
      (((((mem0 ((req + 128#64) + 0#64) ^^^ 47 ||| mem0 ((req + 128#64) + 1#64) ^^^ 110) |||
          (mem0 ((req + 128#64) + 2#64) ^^^ 105 ||| mem0 ((req + 128#64) + 3#64) ^^^ 120)) |||
         ((mem0 ((req + 128#64) + 4#64) ^^^ 47 ||| mem0 ((req + 128#64) + 5#64) ^^^ 115) |||
          (mem0 ((req + 128#64) + 6#64) ^^^ 116 ||| mem0 ((req + 128#64) + 7#64) ^^^ 111))) |||
        ((mem0 ((req + 128#64) + 8#64) ^^^ 114 ||| mem0 ((req + 128#64) + 9#64) ^^^ 101) |||
         mem0 ((req + 128#64) + 10#64) ^^^ 47))) =
      ctBytesDiff ((readMemBytes mem0 (req + 128#64) (r + 12)).take 11) nixStorePrefixBytes := by
    rw [hTake11]
    dsimp only [nixStorePrefixBytes, ctBytesDiff]
    simp only [uint8_or_assoc, uint8_or_zero]
  have hZeroEq : (BitVec.zeroExtend 64
      (((((mem0 ((req + 128#64) + 0#64) ^^^ 47 ||| mem0 ((req + 128#64) + 1#64) ^^^ 110) |||
          (mem0 ((req + 128#64) + 2#64) ^^^ 105 ||| mem0 ((req + 128#64) + 3#64) ^^^ 120)) |||
         ((mem0 ((req + 128#64) + 4#64) ^^^ 47 ||| mem0 ((req + 128#64) + 5#64) ^^^ 115) |||
          (mem0 ((req + 128#64) + 6#64) ^^^ 116 ||| mem0 ((req + 128#64) + 7#64) ^^^ 111))) |||
        ((mem0 ((req + 128#64) + 8#64) ^^^ 114 ||| mem0 ((req + 128#64) + 9#64) ^^^ 101) |||
         mem0 ((req + 128#64) + 10#64) ^^^ 47))).toBitVec == 0#64) =
      decide (ctBytesDiff ((readMemBytes mem0 (req + 128#64) (r + 12)).take 11) nixStorePrefixBytes = 0) := by
    rw [hDiffEq, hc0, bv64_zext_uint8_eq]
  have hEntryEq :
      ((cond (decide (mem0 ((req + 128#64) + 11#64) = 47) || decide (mem0 ((req + 128#64) + 11#64) = 46)) 1#64 0#64) == 0#64) =
      (decide (mem0 ((req + 128#64) + 11#64) ≠ 47) && decide (mem0 ((req + 128#64) + 11#64) ≠ 46)) := by
    by_cases e1 : mem0 ((req + 128#64) + 11#64) = 47 <;>
    by_cases e2 : mem0 ((req + 128#64) + 11#64) = 46 <;>
    simp [e1, e2]
  rw [hZeroEq, hEntryEq, ← hStartOk]
  by_cases hp : ctBytesDiff ((readMemBytes mem0 (req + 128#64) (r + 12)).take 11) nixStorePrefixBytes = 0
  · by_cases he : storeEntryStartOk (readMemBytes mem0 (req + 128#64) (r + 12)) = true <;> simp [hp, he]
  · simp [hp]

private theorem eval_mantleSymlinkPolicyStmts (env : MemEnv) (mem0 : Mem)
    (req symLen : BitVec 64)
    (hReq : lookupMemEnv env 0 = req)
    (hSymLen : lookupMemEnv env 32 = symLen)
    (hLe384 : symLen.toNat ≤ 384) :
    let bs := readMemBytes mem0 (req + 128#64) symLen.toNat
    let expectedDec : Int :=
      if bs.length = 0 then 0
      else if scanSymlink bs = 0 then
        if bs.length = 9 then
          if ctBytesDiff bs devNullBytes = 0 then 0 else -11
        else if bs.length ≥ 12 then
          if ctBytesDiff (bs.take 11) nixStorePrefixBytes = 0 then
            if storeEntryStartOk bs = true then 0 else -11
          else -11
        else -11
      else scanSymlink bs
    let fin := evalMemStmts { env := env, mem := mem0 } mantleSymlinkPolicyStmts
    lookupMemEnv fin.env 240 = BitVec.ofInt 64 expectedDec ∧
    fin.mem = mem0 := by
  let bs := readMemBytes mem0 (req + 128#64) symLen.toNat
  have hBsLen : bs.length = symLen.toNat := readMemBytes_length mem0 (req + 128#64) symLen.toNat
  have hSymBv : BitVec.ofNat 64 symLen.toNat = symLen := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt symLen.isLt
  have hNe0 : (symLen != 0#64) = decide (symLen.toNat ≠ 0) := by
    by_cases h : symLen.toNat = 0
    · have h0 : symLen = 0#64 := BitVec.eq_of_toNat_eq h
      simp [h0]
    · have hne : symLen ≠ 0#64 := fun heq => h (by rw [heq]; rfl)
      simp [h, hne]
  have hBsLen' : (readMemBytes mem0 (req + 128#64) symLen.toNat).length = symLen.toNat := hBsLen
  dsimp only [mantleSymlinkPolicyStmts, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv,
    evalMemBinOp, List.map]
  rw [hSymLen, hNe0]
  simp only [cond_one_zero_ne_zero]
  by_cases hZero : symLen.toNat = 0
  · simp only [hZero, ne_eq, not_true_eq_false, decide_false, Bool.cond_false, condMem_false]
    have hElse3 : evalOperands ((230, 0#64) :: env) [.imm 0#64, .imm 0#64, .imm 0#64] =
        [0#64, 0#64, 0#64] := rfl
    rw [hElse3, condVals_false_3]
    exact ⟨rfl, trivial⟩
  · simp only [hZero, ne_eq, not_false_eq_true, decide_true, Bool.cond_true, hBsLen', ↓reduceIte]
    -- Use evalMemForLoop_eq_evalIterFrom so we NEVER unroll 384 iterations!
    have hForEq := evalMemForLoop_eq_evalIterFrom ((230, 1#64) :: env) 100 [101, 102, 103]
      mantleScanLoopBody [.var 130, .var 131, .var 132] symLen.toNat 0 384
      [0#64, 0#64, 0#64] mem0 (by omega) (by omega) (by omega)
    rw [hSymBv, Nat.sub_zero] at hForEq
    have hScan := eval_mantleScanLoop_from ((230, 1#64) :: env) mem0 req hReq 0 symLen.toNat
      (by omega) 0#64 0
    rcases hScan with ⟨off', prev', hScanEq⟩
    have hZeroExt0 : BitVec.zeroExtend 64 (0 : UInt8).toBitVec = 0#64 := rfl
    rw [hZeroExt0] at hScanEq
    have hLoopFinal :
        evalMemForLoopAux
          (fun iBv cur =>
            let bodyEnv := (100, iBv) :: bindMany ((230, 1#64) :: env) [101, 102, 103] cur.1
            let afterBody := evalMemStmts { env := bodyEnv, mem := cur.2 } mantleScanLoopBody
            (evalOperands afterBody.env [.var 130, .var 131, .var 132], afterBody.mem))
          symLen 0 [0#64, 0#64, 0#64] mem0 384 =
        ([BitVec.ofInt 64 (scanSymlink bs), off', prev'], mem0) := by
      exact Eq.trans hForEq hScanEq
    rw [hLoopFinal]
    dsimp only [bindMany, evalMemStmts, evalMemStmt, evalMemOperand, lookupMemEnv, evalMemBinOp]
    have hScanBounds := scanSymlinkLoop_bounds bs 0
    have hScanEq0 : (BitVec.ofInt 64 (scanSymlink bs) == 0#64) = decide (scanSymlink bs = 0) :=
      ofInt64_eq_zero_iff_small hScanBounds.1 hScanBounds.2
    rw [hScanEq0]
    simp only [condMem_true]
    by_cases hSc : scanSymlink (readMemBytes mem0 (req + 128#64) symLen.toNat) = 0
    · have hSc' : scanSymlink bs = 0 := hSc
      simp only [hSc, hSc', decide_true, Bool.cond_true, ↓reduceIte]
      have hEq9 : (symLen == 9#64) = decide (symLen.toNat = 9) := by
        by_cases h : symLen.toNat = 9
        · have h9 : symLen = 9#64 := BitVec.eq_of_toNat_eq h
          simp [h9]
        · have hne : symLen ≠ 9#64 := fun heq => h (by rw [heq]; rfl)
          simp [h, hne]
      dsimp only [evalOperands, evalMemOperand, lookupMemEnv, evalMemStmts, evalMemStmt,
        evalMemBinOp, condVals, bindMany]
      rw [hSymLen, hEq9]
      by_cases h9 : symLen.toNat = 9
      · simp only [h9, decide_true, Bool.cond_true, ↓reduceIte]
        have hDn := eval_mantleDevNullStmts
          ((235, 1#64) :: (234, 1#64) :: (231, BitVec.ofInt 64 0) ::
            (232, off') :: (233, prev') :: (230, 1#64) :: env) mem0 req hReq
        rcases hDn with ⟨hDnRet, hDnMem⟩
        rw [hDnRet, hDnMem, condMem_true, condMem_true]
        exact ⟨rfl, rfl⟩
      · simp only [h9, decide_false, Bool.cond_false, ↓reduceIte]
        have hGe12Eq : BitVec.ule 12#64 symLen = decide (12 ≤ symLen.toNat) := by
          simp only [BitVec.ule, BitVec.toNat_ofNat]
        dsimp only [emitUle, List.cons_append, List.nil_append, evalMemStmts, evalMemStmt,
          evalMemOperand, lookupMemEnv, evalMemBinOp]
        rw [hSymLen, bv64_sle_xor_signBit, hGe12Eq]
        simp only [cond_one_zero_ne_zero]
        by_cases h12 : 12 ≤ symLen.toNat
        · simp only [h12, decide_true, Bool.cond_true, ↓reduceIte]
          have hNs := eval_mantleNixStoreStmts
            ((247, 1#64) :: (246, symLen ^^^ signBit64) :: (245, 12#64 ^^^ signBit64) ::
              (235, 0#64) :: (234, 1#64) :: (231, BitVec.ofInt 64 0) ::
              (232, off') :: (233, prev') :: (230, 1#64) :: env) mem0 req hReq symLen.toNat h12
          rcases hNs with ⟨hNsRet, hNsMem⟩
          dsimp only [evalOperands, evalMemOperand, lookupMemEnv, condVals, bindMany]
          rw [hNsRet, hNsMem, condMem_true, condMem_false, condMem_true]
          exact ⟨rfl, rfl⟩
        · simp only [h12, decide_false, Bool.cond_false, ↓reduceIte]
          have hElseNs : evalOperands
              ((247, 0#64) :: (246, symLen ^^^ signBit64) :: (245, 12#64 ^^^ signBit64) ::
                (235, 0#64) :: (234, 1#64) :: (231, BitVec.ofInt 64 0) ::
                (232, off') :: (233, prev') :: (230, 1#64) :: env)
              [.imm (BitVec.ofInt 64 (-11)), .imm 0#64, .imm 0#64] =
              [BitVec.ofInt 64 (-11), 0#64, 0#64] := rfl
          rw [hElseNs, condVals_false_3, condMem_false, condMem_false, condMem_true]
          dsimp only [bindMany, evalOperands, evalMemOperand, lookupMemEnv, condVals]
          exact ⟨rfl, rfl⟩
    · have hSc' : scanSymlink bs ≠ 0 := hSc
      simp only [hSc, hSc', decide_false, Bool.cond_false, ↓reduceIte]
      have hElseSc : evalOperands
          ((234, 0#64) :: (231, BitVec.ofInt 64 (scanSymlink bs)) ::
            (232, off') :: (233, prev') :: (230, 1#64) :: env)
          [.var 231, .var 232, .imm 0#64] =
          [BitVec.ofInt 64 (scanSymlink bs), off', 0#64] := rfl
      rw [hElseSc, condVals_false_3]
      dsimp only [bindMany, evalOperands, evalMemOperand, lookupMemEnv, condVals]
      exact ⟨rfl, rfl⟩

private theorem eval_mantleHeaderAndChecks (env : MemEnv) (mem0 : Mem)
    (req flags : BitVec 64)
    (hReq : lookupMemEnv env 0 = req)
    (hFlagsLe3 : UInt64.ofBitVec flags ≤ 3)
    (h15 : lookupMemEnv env 15 = cond ((flags &&& 1#64) == 0#64) 1#64 0#64)
    (h16 : lookupMemEnv env 16 = cond ((flags &&& 2#64) == 0#64) 1#64 0#64) :
    let inp := mantleSealInputOfMem mem0 req 512#64 flags
    let fin := evalMemStmts { env := env, mem := mem0 } (mantleLoadHeaderStmts ++ mantleChecksStmts)
    lookupMemEnv fin.env 290 = BitVec.ofInt 64 (evalMantleSeal inp) ∧
    fin.mem = mem0 := by
  let inp := mantleSealInputOfMem mem0 req 512#64 flags
  rw [evalMemStmts_append]
  let stH := evalMemStmts { env := env, mem := mem0 } mantleLoadHeaderStmts
  have hStH : stH.mem = mem0 ∧
      lookupMemEnv stH.env 0 = req ∧
      lookupMemEnv stH.env 15 = cond ((flags &&& 1#64) == 0#64) 1#64 0#64 ∧
      lookupMemEnv stH.env 16 = cond ((flags &&& 2#64) == 0#64) 1#64 0#64 ∧
      lookupMemEnv stH.env 20 = inp.builder_a.toBitVec ∧
      lookupMemEnv stH.env 21 = inp.builder_b.toBitVec ∧
      lookupMemEnv stH.env 30 = inp.uki_pcr_verified.toBitVec ∧
      lookupMemEnv stH.env 31 = inp.closure_has_nix_binary.toBitVec ∧
      lookupMemEnv stH.env 32 = readU64 mem0 (req + 96#64) ∧
      lookupMemEnv stH.env 33 = inp.sig_verified.toBitVec ∧
      lookupMemEnv stH.env 34 = inp.reserved0.toBitVec ∧
      lookupMemEnv stH.env 35 = inp.reserved1.toBitVec ∧
      lookupMemEnv stH.env 42 = (ctDigestDiff inp.nar_a inp.nar_b).toBitVec := by
    dsimp only [stH, mantleLoadHeaderStmts, evalMemStmts, evalMemStmt, evalMemOperand,
      lookupMemEnv, evalMemBinOp, inp, mantleSealInputOfMem, ctDigestDiff]
    simp only [hReq, h15, h16]
    exact ⟨trivial, trivial, trivial, trivial, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases hStH with ⟨hmH, s0, s15, s16, s20, s21, s30, s31, s32, s33, s34, s35, s42⟩
  have hMkEq : ∀ (s : MemExecState), s.mem = mem0 → s = { env := s.env, mem := mem0 } := by
    intro ⟨e, m⟩ hm; simp only at hm; subst hm; rfl
  have hStHEq := hMkEq stH hmH
  change lookupMemEnv (evalMemStmts stH mantleChecksStmts).env 290 = _ ∧
    (evalMemStmts stH mantleChecksStmts).mem = mem0
  rw [hStHEq]
  have hNoDbl : (cond ((flags &&& 2#64) == 0#64) 1#64 0#64 == 0#64) =
      decide ((inp.flags &&& 2) ≠ 0) := by
    have hEq := bv_eq_uint64_iff (inp.flags &&& 2) 0
    change (cond ((inp.flags.toBitVec &&& 2#64) == 0#64) 1#64 0#64 == 0#64) = _
    have hEq' : ((inp.flags.toBitVec &&& 2#64) == 0#64) = decide ((inp.flags &&& 2) = 0) := hEq
    rw [hEq']
    by_cases h : (inp.flags &&& 2) = 0 <;> simp [h]
  have hNoNix : (cond ((flags &&& 1#64) == 0#64) 1#64 0#64 == 0#64) =
      decide ((inp.flags &&& 1) ≠ 0) := by
    have hEq' : ((inp.flags.toBitVec &&& 1#64) == 0#64) = decide ((inp.flags &&& 1) = 0) :=
      bv_eq_uint64_iff (inp.flags &&& 1) 0
    change (cond ((inp.flags.toBitVec &&& 1#64) == 0#64) 1#64 0#64 == 0#64) = _
    rw [hEq']
    by_cases h : (inp.flags &&& 1) = 0 <;> simp [h]
  dsimp only [mantleChecksStmts, emitUle, List.cons_append, List.nil_append, evalMemStmts,
    evalMemStmt, evalMemOperand, lookupMemEnv, evalMemBinOp]
  simp only [s15, s16, s20, s21, s30, s31, s32, s33, s34, s35, s42,
    bv64_sle_xor_signBit, cond_one_zero_and, cond_one_zero_or, cond_one_zero_ne_zero]
  rw [hNoDbl, hNoNix]
  have cA : (inp.builder_a.toBitVec != 0#64) = decide (inp.builder_a ≠ 0) := bv_ne_uint64_iff inp.builder_a 0
  have cB : (inp.builder_b.toBitVec != 0#64) = decide (inp.builder_b ≠ 0) := bv_ne_uint64_iff inp.builder_b 0
  have cAB : (inp.builder_a.toBitVec != inp.builder_b.toBitVec) = decide (inp.builder_a ≠ inp.builder_b) :=
    bv_ne_uint64_iff inp.builder_a inp.builder_b
  have cDig : ((ctDigestDiff inp.nar_a inp.nar_b).toBitVec == 0#64) =
      decide (ctDigestDiff inp.nar_a inp.nar_b = 0) := bv_eq_uint64_iff (ctDigestDiff inp.nar_a inp.nar_b) 0
  have cUki : (inp.uki_pcr_verified.toBitVec == 1#64) = decide (inp.uki_pcr_verified = 1) :=
    bv_eq_uint64_iff inp.uki_pcr_verified 1
  have cNix : (inp.closure_has_nix_binary.toBitVec == 0#64) = decide (inp.closure_has_nix_binary = 0) :=
    bv_eq_uint64_iff inp.closure_has_nix_binary 0
  have cLen : BitVec.ule (readU64 mem0 (req + 96#64)) 384#64 = decide (inp.symlink_bytes.length ≤ 384) := by
    have hL : inp.symlink_bytes.length = min (readU64 mem0 (req + 96#64)).toNat 385 :=
      readMemBytes_length mem0 (req + 128#64) _
    rw [hL, BitVec.ule]
    have h384 : (384#64 : BitVec 64).toNat = 384 := rfl
    rw [h384]
    by_cases h : (readU64 mem0 (req + 96#64)).toNat ≤ 384
    · rw [decide_eq_true h, decide_eq_true (by omega)]
    · rw [decide_eq_false h, decide_eq_false (by omega)]
  have cSig : (inp.sig_verified.toBitVec == 1#64) = decide (inp.sig_verified = 1) :=
    bv_eq_uint64_iff inp.sig_verified 1
  have cRes : ((inp.reserved0.toBitVec ||| inp.reserved1.toBitVec) == 0#64) =
      decide ((inp.reserved0 ||| inp.reserved1) = 0) :=
    bv_eq_uint64_iff (inp.reserved0 ||| inp.reserved1) 0
  rw [cA, cB, cAB, cDig, cUki, cNix, cLen, cSig, cRes]
  change _ = BitVec.ofInt 64 (evalMantleSeal inp) ∧ _
  unfold evalMantleSeal
  have hLen512 : inp.req_len = 512 := rfl
  have hFl3 : inp.flags ≤ 3 := hFlagsLe3
  simp only [hLen512, hFl3, ↓reduceIte]
  -- Case split Steps 2..8 cleanly using condVals_false_3 on untaken branches!
  have hBldBool : (decide (inp.builder_a ≠ 0) &&
      (decide ((inp.flags &&& 2) ≠ 0) || (decide (inp.builder_b ≠ 0) && decide (inp.builder_a ≠ inp.builder_b)))) =
      decide (inp.builder_a ≠ 0 ∧ ((inp.flags &&& 2) ≠ 0 ∨ (inp.builder_b ≠ 0 ∧ inp.builder_a ≠ inp.builder_b))) := by
    by_cases a : inp.builder_a ≠ 0 <;> by_cases f : (inp.flags &&& 2) ≠ 0 <;>
    by_cases b : inp.builder_b ≠ 0 <;> by_cases ab : inp.builder_a ≠ inp.builder_b <;>
    simp [a, f, b, ab]
  have hDigBool : (decide ((inp.flags &&& 2) ≠ 0) || decide (ctDigestDiff inp.nar_a inp.nar_b = 0)) =
      decide ((inp.flags &&& 2) ≠ 0 ∨ ctDigestDiff inp.nar_a inp.nar_b = 0) := by
    by_cases f : (inp.flags &&& 2) ≠ 0 <;> by_cases d : ctDigestDiff inp.nar_a inp.nar_b = 0 <;> simp [f, d]
  have hNixBool : (decide ((inp.flags &&& 1) ≠ 0) || decide (inp.closure_has_nix_binary = 0)) =
      decide ((inp.flags &&& 1) ≠ 0 ∨ inp.closure_has_nix_binary = 0) := by
    by_cases f : (inp.flags &&& 1) ≠ 0 <;> by_cases n : inp.closure_has_nix_binary = 0 <;> simp [f, n]
  rw [hBldBool, hDigBool, hNixBool]
  by_cases p2 : inp.builder_a ≠ 0 ∧
      ((inp.flags &&& 2) ≠ 0 ∨ (inp.builder_b ≠ 0 ∧ inp.builder_a ≠ inp.builder_b))
  · simp only [eq_true p2, decide_true, Bool.cond_true, condMem_true, ↓reduceIte]
    dsimp only [evalOperands, evalMemOperand, lookupMemEnv, condVals, bindMany]
    simp only [Bool.cond_true]
    by_cases p3 : (inp.flags &&& 2) ≠ 0 ∨ ctDigestDiff inp.nar_a inp.nar_b = 0
    · simp only [eq_true p3, decide_true, Bool.cond_true, condMem_true, ↓reduceIte]
      by_cases p4 : inp.uki_pcr_verified = 1
      · simp only [eq_true p4, decide_true, Bool.cond_true, condMem_true, ↓reduceIte]
        by_cases p5 : (inp.flags &&& 1) ≠ 0 ∨ inp.closure_has_nix_binary = 0
        · simp only [eq_true p5, decide_true, Bool.cond_true, condMem_true, ↓reduceIte]
          by_cases p6 : inp.symlink_bytes.length ≤ 384
          · simp only [eq_true p6, decide_true, Bool.cond_true, condMem_true, ↓reduceIte]
            by_cases p7 : inp.sig_verified = 1
            · simp only [eq_true p7, decide_true, Bool.cond_true, condMem_true, ↓reduceIte]
              by_cases p8 : (inp.reserved0 ||| inp.reserved1) = 0
              · simp only [eq_true p8, decide_true, Bool.cond_true, condMem_true, ↓reduceIte]
                have hSymLe : (readU64 mem0 (req + 96#64)).toNat ≤ 384 := by
                  have hL : inp.symlink_bytes.length =
                      min (readU64 mem0 (req + 96#64)).toNat 385 :=
                    readMemBytes_length mem0 (req + 128#64) _
                  omega
                have hMinEq : min (readU64 mem0 (req + 96#64)).toNat 385 = (readU64 mem0 (req + 96#64)).toNat :=
                  Nat.min_eq_left (by omega)
                have hBsEq : inp.symlink_bytes =
                    readMemBytes mem0 (req + 128#64) (readU64 mem0 (req + 96#64)).toNat := by
                  dsimp only [inp, mantleSealInputOfMem]; rw [hMinEq]
                have hPol := eval_mantleSymlinkPolicyStmts
                  ((68, 1#64) :: (67, inp.reserved0.toBitVec ||| inp.reserved1.toBitVec) ::
                    (66, 1#64) :: (65, 1#64) :: (64, 384#64 ^^^ signBit64) ::
                    (63, readU64 mem0 (req + 96#64) ^^^ signBit64) ::
                    (62, 1#64) :: (61, cond (decide (inp.closure_has_nix_binary = 0)) 1#64 0#64) ::
                    (60, cond (decide ((inp.flags &&& 1) ≠ 0)) 1#64 0#64) ::
                    (59, 1#64) :: (58, 1#64) :: (57, cond (decide (ctDigestDiff inp.nar_a inp.nar_b = 0)) 1#64 0#64) ::
                    (56, 1#64) :: (55, cond (decide ((inp.flags &&& 2) ≠ 0) || (decide (inp.builder_b ≠ 0) && decide (inp.builder_a ≠ inp.builder_b))) 1#64 0#64) ::
                    (54, cond (decide ((inp.flags &&& 2) ≠ 0)) 1#64 0#64) ::
                    (53, cond (decide (inp.builder_b ≠ 0) && decide (inp.builder_a ≠ inp.builder_b)) 1#64 0#64) ::
                    (52, cond (decide (inp.builder_a ≠ inp.builder_b)) 1#64 0#64) ::
                    (51, cond (decide (inp.builder_b ≠ 0)) 1#64 0#64) ::
                    (50, cond (decide (inp.builder_a ≠ 0)) 1#64 0#64) :: stH.env)
                  mem0 req (readU64 mem0 (req + 96#64)) s0 s32 hSymLe
                rcases hPol with ⟨hPolRet, hPolMem⟩
                rw [hPolRet, hPolMem, hBsEq]
                exact ⟨rfl, rfl⟩
              · simp only [eq_false p8, decide_false, Bool.cond_false, condMem_false, ↓reduceIte]
                exact ⟨trivial, trivial⟩
            · simp only [eq_false p7, decide_false, Bool.cond_false, condMem_false, ↓reduceIte]
              exact ⟨trivial, trivial⟩
          · simp only [eq_false p6, decide_false, Bool.cond_false, condMem_false, ↓reduceIte]
            exact ⟨trivial, trivial⟩
        · simp only [eq_false p5, decide_false, Bool.cond_false, condMem_false, ↓reduceIte]
          exact ⟨trivial, trivial⟩
      · simp only [eq_false p4, decide_false, Bool.cond_false, condMem_false, ↓reduceIte]
        exact ⟨trivial, trivial⟩
    · simp only [eq_false p3, decide_false, Bool.cond_false, condMem_false, ↓reduceIte]
      exact ⟨trivial, trivial⟩
  · simp only [eq_false p2, decide_false, Bool.cond_false, condMem_false, ↓reduceIte]
    have hE : evalOperands
        ((56, 0#64) :: (55, cond (decide ((inp.flags &&& 2) ≠ 0) || (decide (inp.builder_b ≠ 0) && decide (inp.builder_a ≠ inp.builder_b))) 1#64 0#64) ::
          (54, cond (decide ((inp.flags &&& 2) ≠ 0)) 1#64 0#64) ::
          (53, cond (decide (inp.builder_b ≠ 0) && decide (inp.builder_a ≠ inp.builder_b)) 1#64 0#64) ::
          (52, cond (decide (inp.builder_a ≠ inp.builder_b)) 1#64 0#64) ::
          (51, cond (decide (inp.builder_b ≠ 0)) 1#64 0#64) ::
          (50, cond (decide (inp.builder_a ≠ 0)) 1#64 0#64) :: stH.env)
        [.imm (BitVec.ofInt 64 (-2)), .imm 0#64, .imm 0#64] =
        [BitVec.ofInt 64 (-2), 0#64, 0#64] := rfl
    rw [hE, condVals_false_3]
    exact ⟨rfl, trivial⟩

/-- **Universal `NobleMemSem` Refinement for `kernels/fleet/mantle_seal_verify.nssa`**:
    For EVERY 4-tuple of 64-bit ABI arguments `(req, audit, reqLen, flags)` and EVERY arbitrary
    initial memory `mem0`, evaluating `mantleSealVerifyMemProg` under `NobleMemSem.evalMemProgram`
    returns the EXACT `BitVec.ofInt 64 (evalMantleSeal (mantleSealInputOfMem mem0 req reqLen flags))`
    and preserves ALL caller memory outside the 32-byte audit buffer `[audit, audit + 32)`. -/
theorem mantle_seal_verify_nssa_refines_model
    (req audit reqLen flags : BitVec 64) (mem0 : Mem) :
    let inp := mantleSealInputOfMem mem0 req reqLen flags
    let res := evalMemProgram mantleSealVerifyMemProg [req, audit, reqLen, flags] mem0
    res.retVal = BitVec.ofInt 64 (evalMantleSeal inp) ∧
    memFramePreserved mem0 res.mem [(audit, 32#64)] := by
  dsimp only [evalMemProgram]
  have hSplit : mantleSealVerifyMemProg.stmts =
      (mantleFlagPreStmts ++
        [ .bin 5 .eq (.var 2) (.imm 512#64),
          .iteMulti [300, 301, 302, 303] (.var 5)
            [ .iteMulti [295, 296, 297, 298] (.var 12)
                (mantleLoadHeaderStmts ++ mantleChecksStmts)
                [.var 290, .var 291, .var 292, .var 18]
                [] [.imm (BitVec.ofInt 64 (-12)), .var 3, .imm 0#64, .imm 0#64] ]
            [.var 295, .var 296, .var 297, .var 298]
            [] [.imm (BitVec.ofInt 64 (-1)), .var 2, .imm 0#64, .var 18] ]) ++
      [ .bufStore (.var 1) (.imm 0#64) (.var 300),
        .bufStore (.var 1) (.imm 1#64) (.var 301),
        .bufStore (.var 1) (.imm 2#64) (.var 302),
        .bufStore (.var 1) (.imm 3#64) (.var 303) ] := by
    simp only [mantleSealVerifyMemProg, List.append_assoc]; rfl
  change lookupMemEnv (evalMemStmts { env := initMemEnv [req, audit, reqLen, flags], mem := mem0 }
      mantleSealVerifyMemProg.stmts).env 300 =
      BitVec.ofInt 64 (evalMantleSeal (mantleSealInputOfMem mem0 req reqLen flags)) ∧
    memFramePreserved mem0
      (evalMemStmts { env := initMemEnv [req, audit, reqLen, flags], mem := mem0 }
        mantleSealVerifyMemProg.stmts).mem [(audit, 32#64)]
  rw [hSplit, evalMemStmts_append]
  have hCore :
      let stCore := evalMemStmts { env := initMemEnv [req, audit, reqLen, flags], mem := mem0 }
        (mantleFlagPreStmts ++
          [ .bin 5 .eq (.var 2) (.imm 512#64),
            .iteMulti [300, 301, 302, 303] (.var 5)
              [ .iteMulti [295, 296, 297, 298] (.var 12)
                  (mantleLoadHeaderStmts ++ mantleChecksStmts)
                  [.var 290, .var 291, .var 292, .var 18]
                  [] [.imm (BitVec.ofInt 64 (-12)), .var 3, .imm 0#64, .imm 0#64] ]
              [.var 295, .var 296, .var 297, .var 298]
              [] [.imm (BitVec.ofInt 64 (-1)), .var 2, .imm 0#64, .var 18] ])
      stCore.mem = mem0 ∧
      lookupMemEnv stCore.env 1 = audit ∧
      lookupMemEnv stCore.env 300 =
        BitVec.ofInt 64 (evalMantleSeal (mantleSealInputOfMem mem0 req reqLen flags)) := by
    rw [evalMemStmts_append]
    have hPre : evalMemStmts { env := initMemEnv [req, audit, reqLen, flags], mem := mem0 }
        mantleFlagPreStmts =
        { env :=
            (18, 3#64 ^^^ (flags &&& 3#64)) :: (17, flags &&& 3#64) ::
            (16, cond ((flags &&& 2#64) == 0#64) 1#64 0#64) ::
            (15, cond ((flags &&& 1#64) == 0#64) 1#64 0#64) ::
            (14, flags &&& 2#64) :: (13, flags &&& 1#64) ::
            (12, cond (BitVec.sle (flags ^^^ signBit64) (3#64 ^^^ signBit64)) 1#64 0#64) ::
            (11, 3#64 ^^^ signBit64) :: (10, flags ^^^ signBit64) ::
            (0, req) :: (1, audit) :: (2, reqLen) :: (3, flags) :: [],
          mem := mem0 } := rfl
    rw [hPre, bv64_sle_xor_signBit, evalMemStmts_cons]
    have hBin : evalMemStmt
        { env :=
            (18, 3#64 ^^^ (flags &&& 3#64)) :: (17, flags &&& 3#64) ::
            (16, cond ((flags &&& 2#64) == 0#64) 1#64 0#64) ::
            (15, cond ((flags &&& 1#64) == 0#64) 1#64 0#64) ::
            (14, flags &&& 2#64) :: (13, flags &&& 1#64) ::
            (12, cond (BitVec.ule flags 3#64) 1#64 0#64) ::
            (11, 3#64 ^^^ signBit64) :: (10, flags ^^^ signBit64) ::
            (0, req) :: (1, audit) :: (2, reqLen) :: (3, flags) :: [],
          mem := mem0 }
        (.bin 5 .eq (.var 2) (.imm 512#64)) =
        { env :=
            (5, cond (reqLen == 512#64) 1#64 0#64) ::
            (18, 3#64 ^^^ (flags &&& 3#64)) :: (17, flags &&& 3#64) ::
            (16, cond ((flags &&& 2#64) == 0#64) 1#64 0#64) ::
            (15, cond ((flags &&& 1#64) == 0#64) 1#64 0#64) ::
            (14, flags &&& 2#64) :: (13, flags &&& 1#64) ::
            (12, cond (BitVec.ule flags 3#64) 1#64 0#64) ::
            (11, 3#64 ^^^ signBit64) :: (10, flags ^^^ signBit64) ::
            (0, req) :: (1, audit) :: (2, reqLen) :: (3, flags) :: [],
          mem := mem0 } := rfl
    rw [hBin]
    have hLenEq : (reqLen == 512#64) = decide (reqLen.toInt = 512) :=
      bv64_beq_iff_toInt_small (n := 512) (by decide)
    have hFlEq : BitVec.ule flags 3#64 = decide (UInt64.ofBitVec flags ≤ 3) :=
      bv_ule_uint64_iff (UInt64.ofBitVec flags) 3
    rw [hLenEq, hFlEq]
    by_cases h512 : reqLen.toInt = 512
    · simp only [h512, decide_true, Bool.cond_true]
      have hP1 := evalMemStmts_iteMulti4_true_projs
        (st := MemExecState.mk
            ((5, 1#64) :: (18, 3#64 ^^^ (flags &&& 3#64)) :: (17, flags &&& 3#64) ::
             (16, cond ((flags &&& 2#64) == 0#64) 1#64 0#64) ::
             (15, cond ((flags &&& 1#64) == 0#64) 1#64 0#64) ::
             (14, flags &&& 2#64) :: (13, flags &&& 1#64) ::
             (12, cond (decide (UInt64.ofBitVec flags ≤ 3)) 1#64 0#64) ::
             (11, 3#64 ^^^ signBit64) :: (10, flags ^^^ signBit64) ::
             (0, req) :: (1, audit) :: (2, reqLen) :: (3, flags) :: []) mem0)
        (v0 := 300) (v1 := 301) (v2 := 302) (v3 := 303) (condOp := .var 5)
        (thenStmts :=
          [ .iteMulti [295, 296, 297, 298] (.var 12)
              (mantleLoadHeaderStmts ++ mantleChecksStmts)
              [.var 290, .var 291, .var 292, .var 18]
              [] [.imm (BitVec.ofInt 64 (-12)), .var 3, .imm 0#64, .imm 0#64] ])
        (t0 := .var 295) (t1 := .var 296) (t2 := .var 297) (t3 := .var 298)
        (elseStmts := [])
        (e0 := .imm (BitVec.ofInt 64 (-1))) (e1 := .var 2) (e2 := .imm 0#64) (e3 := .var 18)
        rfl rfl rfl rfl rfl rfl
      refine ⟨?_, hP1.2.1, ?_⟩
      · rw [hP1.1]
        by_cases hFl3 : UInt64.ofBitVec flags ≤ 3
        · simp only [hFl3, decide_true, Bool.cond_true]
          have hP2 := evalMemStmts_iteMulti4_true_projs
            (st := MemExecState.mk
                ((5, 1#64) :: (18, 3#64 ^^^ (flags &&& 3#64)) :: (17, flags &&& 3#64) ::
                 (16, cond ((flags &&& 2#64) == 0#64) 1#64 0#64) ::
                 (15, cond ((flags &&& 1#64) == 0#64) 1#64 0#64) ::
                 (14, flags &&& 2#64) :: (13, flags &&& 1#64) ::
                 (12, 1#64) :: (11, 3#64 ^^^ signBit64) :: (10, flags ^^^ signBit64) ::
                 (0, req) :: (1, audit) :: (2, reqLen) :: (3, flags) :: []) mem0)
            (v0 := 295) (v1 := 296) (v2 := 297) (v3 := 298) (condOp := .var 12)
            (thenStmts := mantleLoadHeaderStmts ++ mantleChecksStmts)
            (t0 := .var 290) (t1 := .var 291) (t2 := .var 292) (t3 := .var 18)
            (elseStmts := [])
            (e0 := .imm (BitVec.ofInt 64 (-12))) (e1 := .var 3) (e2 := .imm 0#64) (e3 := .imm 0#64)
            rfl rfl rfl rfl rfl rfl
          exact hP2.1.trans (eval_mantleHeaderAndChecks _ mem0 req flags rfl hFl3 rfl rfl).2
        · simp only [hFl3, decide_false, Bool.cond_false]
          have hP2 := evalMemStmts_iteMulti4_false_projs
            (st := MemExecState.mk
                ((5, 1#64) :: (18, 3#64 ^^^ (flags &&& 3#64)) :: (17, flags &&& 3#64) ::
                 (16, cond ((flags &&& 2#64) == 0#64) 1#64 0#64) ::
                 (15, cond ((flags &&& 1#64) == 0#64) 1#64 0#64) ::
                 (14, flags &&& 2#64) :: (13, flags &&& 1#64) ::
                 (12, 0#64) :: (11, 3#64 ^^^ signBit64) :: (10, flags ^^^ signBit64) ::
                 (0, req) :: (1, audit) :: (2, reqLen) :: (3, flags) :: []) mem0)
            (v0 := 295) (v1 := 296) (v2 := 297) (v3 := 298) (condOp := .var 12)
            (thenStmts := mantleLoadHeaderStmts ++ mantleChecksStmts)
            (t0 := .var 290) (t1 := .var 291) (t2 := .var 292) (t3 := .var 18)
            (elseStmts := [])
            (e0 := .imm (BitVec.ofInt 64 (-12))) (e1 := .var 3) (e2 := .imm 0#64) (e3 := .imm 0#64)
            rfl rfl rfl rfl rfl rfl
          exact hP2.1
      · rw [hP1.2.2]
        dsimp only [evalMemOperand]
        by_cases hFl3 : UInt64.ofBitVec flags ≤ 3
        · simp only [hFl3, decide_true, Bool.cond_true]
          have hP2 := evalMemStmts_iteMulti4_true_projs
            (st := MemExecState.mk
                ((5, 1#64) :: (18, 3#64 ^^^ (flags &&& 3#64)) :: (17, flags &&& 3#64) ::
                 (16, cond ((flags &&& 2#64) == 0#64) 1#64 0#64) ::
                 (15, cond ((flags &&& 1#64) == 0#64) 1#64 0#64) ::
                 (14, flags &&& 2#64) :: (13, flags &&& 1#64) ::
                 (12, 1#64) :: (11, 3#64 ^^^ signBit64) :: (10, flags ^^^ signBit64) ::
                 (0, req) :: (1, audit) :: (2, reqLen) :: (3, flags) :: []) mem0)
            (v0 := 295) (v1 := 296) (v2 := 297) (v3 := 298) (condOp := .var 12)
            (thenStmts := mantleLoadHeaderStmts ++ mantleChecksStmts)
            (t0 := .var 290) (t1 := .var 291) (t2 := .var 292) (t3 := .var 18)
            (elseStmts := [])
            (e0 := .imm (BitVec.ofInt 64 (-12))) (e1 := .var 3) (e2 := .imm 0#64) (e3 := .imm 0#64)
            rfl rfl rfl rfl rfl rfl
          rw [hP2.2.2]
          dsimp only [evalMemOperand]
          rw [(eval_mantleHeaderAndChecks _ mem0 req flags rfl hFl3 rfl rfl).1]
          have hReqLenEq : reqLen = 512#64 := (bv64_toInt_eq_small (n := 512) (by decide)).mp h512
          subst hReqLenEq
          rfl
        · simp only [hFl3, decide_false, Bool.cond_false]
          have hP2 := evalMemStmts_iteMulti4_false_projs
            (st := MemExecState.mk
                ((5, 1#64) :: (18, 3#64 ^^^ (flags &&& 3#64)) :: (17, flags &&& 3#64) ::
                 (16, cond ((flags &&& 2#64) == 0#64) 1#64 0#64) ::
                 (15, cond ((flags &&& 1#64) == 0#64) 1#64 0#64) ::
                 (14, flags &&& 2#64) :: (13, flags &&& 1#64) ::
                 (12, 0#64) :: (11, 3#64 ^^^ signBit64) :: (10, flags ^^^ signBit64) ::
                 (0, req) :: (1, audit) :: (2, reqLen) :: (3, flags) :: []) mem0)
            (v0 := 295) (v1 := 296) (v2 := 297) (v3 := 298) (condOp := .var 12)
            (thenStmts := mantleLoadHeaderStmts ++ mantleChecksStmts)
            (t0 := .var 290) (t1 := .var 291) (t2 := .var 292) (t3 := .var 18)
            (elseStmts := [])
            (e0 := .imm (BitVec.ofInt 64 (-12))) (e1 := .var 3) (e2 := .imm 0#64) (e3 := .imm 0#64)
            rfl rfl rfl rfl rfl rfl
          rw [hP2.2.2]
          dsimp only [evalMemOperand]
          unfold evalMantleSeal mantleSealInputOfMem
          simp only [h512, hFl3, ↓reduceIte]
    · simp only [h512, decide_false, Bool.cond_false]
      have hP1 := evalMemStmts_iteMulti4_false_projs
        (st := MemExecState.mk
            ((5, 0#64) :: (18, 3#64 ^^^ (flags &&& 3#64)) :: (17, flags &&& 3#64) ::
             (16, cond ((flags &&& 2#64) == 0#64) 1#64 0#64) ::
             (15, cond ((flags &&& 1#64) == 0#64) 1#64 0#64) ::
             (14, flags &&& 2#64) :: (13, flags &&& 1#64) ::
             (12, cond (decide (UInt64.ofBitVec flags ≤ 3)) 1#64 0#64) ::
             (11, 3#64 ^^^ signBit64) :: (10, flags ^^^ signBit64) ::
             (0, req) :: (1, audit) :: (2, reqLen) :: (3, flags) :: []) mem0)
        (v0 := 300) (v1 := 301) (v2 := 302) (v3 := 303) (condOp := .var 5)
        (thenStmts :=
          [ .iteMulti [295, 296, 297, 298] (.var 12)
              (mantleLoadHeaderStmts ++ mantleChecksStmts)
              [.var 290, .var 291, .var 292, .var 18]
              [] [.imm (BitVec.ofInt 64 (-12)), .var 3, .imm 0#64, .imm 0#64] ])
        (t0 := .var 295) (t1 := .var 296) (t2 := .var 297) (t3 := .var 298)
        (elseStmts := [])
        (e0 := .imm (BitVec.ofInt 64 (-1))) (e1 := .var 2) (e2 := .imm 0#64) (e3 := .var 18)
        rfl rfl rfl rfl rfl rfl
      refine ⟨hP1.1, hP1.2.1, ?_⟩
      rw [hP1.2.2]
      dsimp only [evalMemOperand]
      unfold evalMantleSeal mantleSealInputOfMem
      simp only [h512, ↓reduceIte]
  exact eval_audit4_stores _ mem0 300 301 302 303 audit _ hCore.1 hCore.2.1 hCore.2.2

private theorem evalMantleSeal_bounds (inp : MantleSealInput) :
    -20 ≤ evalMantleSeal inp ∧ evalMantleSeal inp ≤ 0 := by
  have hIte : ∀ {p : Prop} [Decidable p] {a b : Int},
      (-20 ≤ a ∧ a ≤ 0) → (-20 ≤ b ∧ b ≤ 0) →
      (-20 ≤ (if p then a else b) ∧ (if p then a else b) ≤ 0) := by
    intro p _ a b ha hb; by_cases hp : p <;> simp [hp, ha, hb]
  unfold evalMantleSeal
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  refine hIte ?_ (by omega)
  refine hIte (by omega) ?_
  refine hIte ?_ (scanSymlinkLoop_bounds inp.symlink_bytes 0)
  refine hIte (hIte (by omega) (by omega)) ?_
  exact hIte (hIte (hIte (by omega) (by omega)) (by omega)) (by omega)

private theorem evalMantleSeal_ofInt_eq_zero_imp (inp : MantleSealInput)
    (hEq : BitVec.ofInt 64 (evalMantleSeal inp) = 0#64) :
    evalMantleSeal inp = 0 := by
  have ⟨hlo, hhi⟩ := evalMantleSeal_bounds inp
  have hiff := ofInt64_eq_zero_iff_small hlo hhi
  rw [hEq, beq_self_eq_true] at hiff
  exact of_decide_eq_true hiff.symm

/-- Default-policy (`flags = 0`) Zero-Nix & Double-Build enforcement proved directly over
    `NobleMemSem.evalMemProgram mantleSealVerifyMemProg`. -/
theorem mantle_seal_verify_nssa_default_flags_enforces_both
    (req audit reqLen : BitVec 64) (mem0 : Mem)
    (hAdmit : (evalMemProgram mantleSealVerifyMemProg [req, audit, reqLen, 0#64] mem0).retVal = 0#64) :
    let inp := mantleSealInputOfMem mem0 req reqLen 0#64
    inp.closure_has_nix_binary = 0 ∧
    inp.builder_a ≠ 0 ∧ inp.builder_b ≠ 0 ∧ inp.builder_a ≠ inp.builder_b ∧
    inp.nar_a = inp.nar_b := by
  have hRef := (mantle_seal_verify_nssa_refines_model req audit reqLen 0#64 mem0).1
  rw [hAdmit] at hRef
  exact mantle_seal_default_flags_enforces_both _ (evalMantleSeal_ofInt_eq_zero_imp _ hRef.symm) rfl

/-- Symlink confinement (`/dev/null` or `/nix/store/<entry>`, zero `..`) proved directly over
    `NobleMemSem.evalMemProgram mantleSealVerifyMemProg`. -/
theorem mantle_seal_verify_nssa_symlink_confined
    (req audit reqLen flags : BitVec 64) (mem0 : Mem)
    (hAdmit : (evalMemProgram mantleSealVerifyMemProg [req, audit, reqLen, flags] mem0).retVal = 0#64)
    (hNonEmpty : (mantleSealInputOfMem mem0 req reqLen flags).symlink_bytes.length > 0) :
    let inp := mantleSealInputOfMem mem0 req reqLen flags
    (inp.symlink_bytes = devNullBytes ∨ isNixStorePrefix inp.symlink_bytes) ∧
    ¬ hasDotDot inp.symlink_bytes := by
  have hRef := (mantle_seal_verify_nssa_refines_model req audit reqLen flags mem0).1
  rw [hAdmit] at hRef
  exact mantle_seal_symlink_confined_to_store_or_dev_null _
    (evalMantleSeal_ofInt_eq_zero_imp _ hRef.symm) hNonEmpty

/-- End-to-end cryptographic producer composition proved directly over
    `NobleMemSem.evalMemProgram mantleSealVerifyMemProg`. -/
theorem mantle_seal_verify_nssa_composed_with_crypto_producers
    (VerifyMantleSig VerifyUkiPcr : Prop)
    (req audit reqLen : BitVec 64) (mem0 : Mem)
    (hSigBound : (mantleSealInputOfMem mem0 req reqLen 0#64).sig_verified = 1 → VerifyMantleSig)
    (hPcrBound : (mantleSealInputOfMem mem0 req reqLen 0#64).uki_pcr_verified = 1 → VerifyUkiPcr)
    (hAdmit : (evalMemProgram mantleSealVerifyMemProg [req, audit, reqLen, 0#64] mem0).retVal = 0#64) :
    let inp := mantleSealInputOfMem mem0 req reqLen 0#64
    VerifyMantleSig ∧
    VerifyUkiPcr ∧
    inp.builder_a ≠ 0 ∧ inp.builder_b ≠ 0 ∧ inp.builder_a ≠ inp.builder_b ∧
    inp.nar_a = inp.nar_b ∧
    inp.closure_has_nix_binary = 0 := by
  have hRef := (mantle_seal_verify_nssa_refines_model req audit reqLen 0#64 mem0).1
  rw [hAdmit] at hRef
  exact mantle_seal_composed_with_crypto_producers VerifyMantleSig VerifyUkiPcr _
    hSigBound hPcrBound rfl (evalMantleSeal_ofInt_eq_zero_imp _ hRef.symm)

/-- Read-only request-buffer non-interference for `mantle_seal_verify.nssa` when disjoint from `%audit`. -/
theorem mantle_seal_verify_nssa_req_untouched_when_disjoint
    (req audit reqLen flags : BitVec 64) (mem0 : Mem)
    (hwReq : noWrapB (req, 512#64) = true)
    (hwAudit : noWrapB (audit, 32#64) = true)
    (hDisj : rangesDisjointB (req, 512#64) (audit, 32#64) = true) :
    let res := evalMemProgram mantleSealVerifyMemProg [req, audit, reqLen, flags] mem0
    ∀ addr : BitVec 64, inRange addr (req, 512#64) → res.mem addr = mem0 addr :=
  memFramePreserved_disjoint_req_untouched mem0 _ req audit 512#64
    (mantle_seal_verify_nssa_refines_model req audit reqLen flags mem0).2 hwReq hwAudit hDisj

end FleetStoreWorldRefineProof

#print axioms FleetStoreWorldRefineProof.onix_mesh_drop_nssa_refines_model
#print axioms FleetStoreWorldRefineProof.onix_mesh_drop_nssa_strictly_increasing
#print axioms FleetStoreWorldRefineProof.onix_mesh_drop_nssa_terminal_absorbing
#print axioms FleetStoreWorldRefineProof.rising_tide_gate_nssa_refines_model
#print axioms FleetStoreWorldRefineProof.rising_tide_gate_nssa_substitution_always_denied
#print axioms FleetStoreWorldRefineProof.rising_tide_gate_nssa_empty_non_claims_always_denied
#print axioms FleetStoreWorldRefineProof.quorum_auth_composed_with_verified_sig_producer
#print axioms FleetStoreWorldRefineProof.mantle_seal_composed_with_crypto_producers
#print axioms FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_refines_model
#print axioms FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_admitted_preserves_allowlist
#print axioms FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_admitted_preserves_two_channels
#print axioms FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_admitted_forbids_gc_blessed
#print axioms FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_non_gc_requires_watchdog
#print axioms FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_preserves_iphone_se_quorum
#print axioms FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_admitted_framing
#print axioms FleetStoreWorldRefineProof.onixos_rescue_guard_nssa_req_untouched_when_disjoint
#print axioms FleetStoreWorldRefineProof.aspen_quorum_auth_nssa_refines_model
#print axioms FleetStoreWorldRefineProof.aspen_quorum_auth_nssa_no_ttl_escalation
#print axioms FleetStoreWorldRefineProof.aspen_quorum_auth_nssa_tier2_requires_two_distinct_shards
#print axioms FleetStoreWorldRefineProof.aspen_quorum_auth_nssa_composed_with_verified_sig_producer
#print axioms FleetStoreWorldRefineProof.aspen_quorum_auth_nssa_req_untouched_when_disjoint
#print axioms FleetStoreWorldRefineProof.mantle_seal_verify_nssa_refines_model
#print axioms FleetStoreWorldRefineProof.mantle_seal_verify_nssa_default_flags_enforces_both
#print axioms FleetStoreWorldRefineProof.mantle_seal_verify_nssa_symlink_confined
#print axioms FleetStoreWorldRefineProof.mantle_seal_verify_nssa_composed_with_crypto_producers
#print axioms FleetStoreWorldRefineProof.mantle_seal_verify_nssa_req_untouched_when_disjoint
