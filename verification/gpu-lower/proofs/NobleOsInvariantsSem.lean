/-
  NobleOsInvariantsSem.lean
  =========================
  Track 2 (Pure Noble OS End-to-End Formal Security Invariants):
  Closes the gap between high-level Pure Noble OS security invariants and
  `X86_64StoreWorldSem` machine-code refinement proofs in one unbroken
  Lean 4.35 + `nanoda_bin` (8 MiB stack) + `leanchecker-paranoid --fresh` chain.

  Exact executable state-machine specifications matching the 5 Lean-proved
  Pure Noble OS `.nssa` kernels (`kernels/os/*.nssa`):
    1. `os_cap_arena_exec`    — Generational Capability Arena (32 slots, 5-bit rights, epochs)
    2. `os_linear_ring_exec`  — 16-Slot Linear-Ownership SPSC IPC Ring
    3. `os_cafs_engine_exec`  — Content-Addressed Filesystem Metadata Engine (CAFS)
    4. `os_sip_exec_step`     — Dynamic SIP Admission, Hot-Swap Subsumption & Linear Migration
    5. `os_mesh_proto_exec`   — NMSH v1 24-Byte Canonical Mesh Codec & Hop-Bounded Delegation
    6. End-to-End Machine-Code Bridge (`store_world_pcc_preserves_os_invariant`,
       `store_world_pcc_refines_abstract_os_step`,
       `store_world_pcc_inclusive_preserves_os_invariant`,
       `store_world_pcc_preserves_os_invariant_trace`) connecting
       `X86_64StoreWorldSem.validateStoreWorldLinked_sound` /
       `validateStoreWorldLinked_inclusive_sound` directly to hardware `post.mem`.

  Verification Discipline:
    - ZERO `sorry`, ZERO `admit`, ZERO custom `axiom`, ZERO `bv_decide`.
    - `#print axioms` on EVERY exported theorem is strictly a subset of
      `["propext", "Classical.choice", "Quot.sound"]`.
-/

import X86_64StoreWorldSem

namespace NobleOsInvariantsSem

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem

@[simp] private theorem int_2_ne_1 : (2 : Int) ≠ 1 := by decide
@[simp] private theorem int_3_ne_1 : (3 : Int) ≠ 1 := by decide
@[simp] private theorem int_3_ne_2 : (3 : Int) ≠ 2 := by decide
@[simp] private theorem int_4_ne_1 : (4 : Int) ≠ 1 := by decide
@[simp] private theorem int_4_ne_2 : (4 : Int) ≠ 2 := by decide
@[simp] private theorem int_4_ne_3 : (4 : Int) ≠ 3 := by decide
@[simp] private theorem int_neg1_ne_0 : (-1 : Int) ≠ 0 := by decide
@[simp] private theorem int_neg2_ne_0 : (-2 : Int) ≠ 0 := by decide
@[simp] private theorem int_neg3_ne_0 : (-3 : Int) ≠ 0 := by decide
@[simp] private theorem int_neg4_ne_0 : (-4 : Int) ≠ 0 := by decide
@[simp] private theorem int_neg19_ne_0 : (-19 : Int) ≠ 0 := by decide
@[simp] private theorem int_neg30_ne_0 : (-30 : Int) ≠ 0 := by decide
@[simp] private theorem int_neg40_ne_0 : (-40 : Int) ≠ 0 := by decide
@[simp] private theorem int_neg41_ne_0 : (-41 : Int) ≠ 0 := by decide
@[simp] private theorem int_neg42_ne_0 : (-42 : Int) ≠ 0 := by decide
@[simp] private theorem int_neg43_ne_0 : (-43 : Int) ≠ 0 := by decide

/-! ============================================================================
    SECTION 0: Shared Finite-Slot, BitVec & Little-Endian Helpers
    ============================================================================ -/

/-- Functional update on a fixed-size `Fin n`-indexed slot table. -/
def setFinSlot {n : Nat} {α : Type} (slots : Fin n → α) (idx : Fin n) (val : α) : Fin n → α :=
  fun i => if i = idx then val else slots i

private theorem setFinSlot_same {n : Nat} {α : Type} (slots : Fin n → α) (idx : Fin n) (val : α) :
    setFinSlot slots idx val idx = val := by
  simp [setFinSlot]

private theorem setFinSlot_ne {n : Nat} {α : Type} (slots : Fin n → α) {i idx : Fin n} (val : α)
    (hne : i ≠ idx) : setFinSlot slots idx val i = slots i := by
  simp [setFinSlot, hne]

private theorem bv64_add_one_ne (x : BitVec 64) : x + 1#64 ≠ x := by
  intro h
  have h1 : (x + 1#64).toNat = x.toNat := congrArg BitVec.toNat h
  rw [BitVec.toNat_add] at h1
  have h1n : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [h1n] at h1
  have hx : x.toNat < 2 ^ 64 := x.isLt
  omega

private theorem bv64_flip_bit_ne (x : BitVec 64) (bitIdx : Nat) (hbit : bitIdx < 64) :
    x ^^^ (1#64 <<< bitIdx) ≠ x := by
  intro heq
  have hlsb := congrArg (fun v : BitVec 64 => v.getLsbD bitIdx) heq
  simp [hbit] at hlsb

private theorem bv64_and_not_self_zero (a b : BitVec 64) :
    ((a &&& b) &&& ~~~a) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases a.getLsbD i <;> simp

private theorem bv64_and_self_subset_left (a b : BitVec 64) :
    ((a &&& b) &&& a) = (a &&& b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem bv64_and_self_subset_right (a b : BitVec 64) :
    ((a &&& b) &&& b) = (a &&& b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and]
  cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

private theorem bv64_and_not_right_zero (a b : BitVec 64) :
    ((a &&& b) &&& ~~~b) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
  cases b.getLsbD i <;> simp

private theorem bv64_and_subset_trans {a b c : BitVec 64}
    (hab : (a &&& b) = a) (hbc : (b &&& c) = b) : (a &&& c) = a := by
  calc
    a &&& c = (a &&& b) &&& c := by rw [hab]
    _ = a &&& (b &&& c) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, Bool.and_assoc]
    _ = a &&& b := by rw [hbc]
    _ = a := hab

private theorem bv64_and_le_left (a b : BitVec 64) : (a &&& b).toNat ≤ a.toNat := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_left

private theorem bv64_and_eq_zero_of_mask {a b m : BitVec 64} (ha : (a &&& m) = 0#64) :
    ((a &&& b) &&& m) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hai := congrArg (fun v : BitVec 64 => v.getLsbD i) ha
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hai ⊢
  cases hm : m.getLsbD i
  · simp
  · rw [hm] at hai
    simp at hai
    simp [hai]

private theorem bv64_xor_ne_zero_of_ne {a b : BitVec 64} (hne : a ≠ b) :
    (a ^^^ b) ≠ 0#64 := by
  intro h0
  apply hne
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at hi0
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at hi0 ⊢

private theorem bv64_or_ne_zero_left {a b : BitVec 64} (ha : a ≠ 0#64) :
    (a ||| b) ≠ 0#64 := by
  intro h0
  apply ha
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi0
  simp [hi0.1]

private theorem bv64_or_ne_zero_right {a b : BitVec 64} (hb : b ≠ 0#64) :
    (a ||| b) ≠ 0#64 := by
  intro h0
  apply hb
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 := congrArg (fun v : BitVec 64 => v.getLsbD i) h0
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at hi0
  simp [hi0.2]

/-- Generic `List.countP` equality when two predicates agree on every element of `l`. -/
private theorem countP_congr_mem {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.countP p = l.countP q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    have ha : p a = q a := h a (List.mem_cons_self ..)
    have htl : tl.countP p = tl.countP q := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp [List.countP_cons, ha, htl]

/-- Generic `List.countP` increment when `q` flips a single `k ∈ l` (in a `Nodup` list)
from `false` to `true`. -/
private theorem countP_update_false_to_true {α : Type} [DecidableEq α]
    (l : List α) (hnodup : l.Nodup) (k : α) (hk : k ∈ l) (p q : α → Bool)
    (hpk : p k = false) (hqk : q k = true)
    (hother : ∀ x, x ≠ k → q x = p x) :
    l.countP q = l.countP p + 1 := by
  induction l with
  | nil => cases hk
  | cons a tl ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨haNotMem, htlNodup⟩
    by_cases hak : a = k
    · subst hak
      have htlEq : tl.countP q = tl.countP p := by
        apply countP_congr_mem
        intro x hx
        have hne : x ≠ a := fun h => haNotMem (h ▸ hx)
        exact hother x hne
      simp [hpk, hqk, htlEq]
    · have hkTl : k ∈ tl := by
        cases List.mem_cons.mp hk with
        | inl heq => exact absurd heq.symm hak
        | inr hmem => exact hmem
      have hqa : q a = p a := hother a hak
      have htlInc := ih htlNodup hkTl
      simp [List.countP_cons, hqa, htlInc]
      omega

/-- Generic `List.countP` decrement when `q` flips a single `k ∈ l` (in a `Nodup` list)
from `true` to `false`. -/
private theorem countP_update_true_to_false {α : Type} [DecidableEq α]
    (l : List α) (hnodup : l.Nodup) (k : α) (hk : k ∈ l) (p q : α → Bool)
    (hpk : p k = true) (hqk : q k = false)
    (hother : ∀ x, x ≠ k → q x = p x) :
    l.countP p = l.countP q + 1 := by
  exact countP_update_false_to_true l hnodup k hk q p hqk hpk (fun x hne => (hother x hne).symm)

/-! ============================================================================
    SECTION 1: Generational Capability Arena (`os_cap_arena_exec`)
    Matches `kernels/os/os_cap_arena.nssa` byte-for-byte.
    ============================================================================ -/

/-- Exact 5-bit capability rights & arena constants matching `os_cap_arena.nssa`. -/
abbrev CAP_RIGHT_READ        : BitVec 64 := 1#64
abbrev CAP_RIGHT_WRITE       : BitVec 64 := 2#64
abbrev CAP_RIGHT_EXEC        : BitVec 64 := 4#64
abbrev CAP_RIGHT_DELEGATE    : BitVec 64 := 8#64
abbrev CAP_RIGHT_SCHEME_BIND : BitVec 64 := 16#64
abbrev CAP_RIGHT_ALL         : BitVec 64 := 0x1F#64
abbrev CAP_BAD_RIGHTS_MASK   : BitVec 64 := 0xFFFFFFFFFFFFFFE0#64
abbrev CAP_ARENA_SLOTS       : Nat := 32

/-- Exact capability arena opcodes & error codes matching `os_cap_arena.nssa`. -/
abbrev OP_CAP_MINT       : Int := 1
abbrev OP_CAP_CHECK      : Int := 2
abbrev OP_CAP_ATTENUATE  : Int := 3
abbrev OP_CAP_REVOKE     : Int := 4

abbrev OS_OK              : Int := 0
abbrev ERR_CAP_FULL       : Int := -1
abbrev ERR_CAP_INVALID_OP : Int := -2
abbrev ERR_CAP_DENIED     : Int := -30

/-- Single capability slot (32 bytes LE in `%arena`: `in_use`, `scheme_id`, `rights`, `epoch`). -/
structure CapSlot where
  inUse    : Bool
  schemeId : BitVec 64
  rights   : BitVec 64
  epoch    : BitVec 64
  deriving DecidableEq, Repr

/-- Complete state of the 32-slot generational capability arena. -/
structure CapArenaState where
  nextEpoch   : BitVec 64
  activeCount : BitVec 64
  slots       : Fin 32 → CapSlot

/-- Pure bitmask attenuation operation used by `os_cap_arena_exec` (`OP_CAP_ATTENUATE`). -/
@[simp] def capAttenuateRights (rights mask : BitVec 64) : BitVec 64 :=
  rights &&& mask

/-- Find lowest free slot index in `0..32`, matching the high-to-low scan in `os_cap_arena.nssa`. -/
def capFindLowestFree (slots : Fin 32 → CapSlot) : Option (Fin 32) :=
  (List.finRange 32).find? (fun i => !(slots i).inUse)

/-- Decode a capability handle `(slotIdx, expectedEpoch)` against `st`. -/
def capDecodeLiveHandle (st : CapArenaState) (slotIdx expectedEpoch : BitVec 64) :
    Option (Fin 32) :=
  if h : slotIdx.toNat < 32 then
    if (st.slots ⟨slotIdx.toNat, h⟩).inUse && ((st.slots ⟨slotIdx.toNat, h⟩).epoch == expectedEpoch) then
      some ⟨slotIdx.toNat, h⟩
    else
      none
  else
    none

private theorem capDecodeLiveHandle_some {st : CapArenaState} {slotIdx epoch : BitVec 64} {idx : Fin 32}
    (hdec : capDecodeLiveHandle st slotIdx epoch = some idx) :
    ∃ (hlt : slotIdx.toNat < 32),
      idx = ⟨slotIdx.toNat, hlt⟩ ∧
      (st.slots idx).inUse = true ∧
      (st.slots idx).epoch = epoch := by
  unfold capDecodeLiveHandle at hdec
  by_cases hlt : slotIdx.toNat < 32
  · simp only [hlt, ↓reduceDIte] at hdec
    by_cases hc : (st.slots ⟨slotIdx.toNat, hlt⟩).inUse &&
        ((st.slots ⟨slotIdx.toNat, hlt⟩).epoch == epoch)
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hdec
      subst hdec
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hlt, rfl, hc.1, hc.2⟩
    · simp [hc] at hdec
  · simp [hlt] at hdec

/-- Exact executable state-machine specification of `os_cap_arena_exec`:
returns `(rc, st', r0, r1)`. -/
def capArenaStep (st : CapArenaState) (op : Int) (a0 a1 a2 a3 : BitVec 64) :
    Int × CapArenaState × BitVec 64 × BitVec 64 :=
  if op = 1 then -- OP_CAP_MINT
    if (a0.toNat < 9) && ((a1 &&& CAP_BAD_RIGHTS_MASK) == 0#64) then
      match capFindLowestFree st.slots with
      | some idx =>
        let ne1 := st.nextEpoch + 1#64
        let newSlot : CapSlot := { inUse := true, schemeId := a0, rights := a1, epoch := ne1 }
        let st' : CapArenaState := {
          nextEpoch := ne1
          activeCount := st.activeCount + 1#64
          slots := setFinSlot st.slots idx newSlot
        }
        (OS_OK, st', BitVec.ofNat 64 idx.val, ne1)
      | none =>
        (ERR_CAP_FULL, st, 0#64, 0#64)
    else
      (ERR_CAP_DENIED, st, 0#64, 0#64)
  else if op = 2 then -- OP_CAP_CHECK
    match capDecodeLiveHandle st a0 a1 with
    | some idx =>
      let sl := st.slots idx
      if (sl.schemeId == a2) && ((sl.rights &&& a3) == a3) then
        (OS_OK, st, 0#64, 0#64)
      else
        (ERR_CAP_DENIED, st, 0#64, 0#64)
    | none =>
      (ERR_CAP_DENIED, st, 0#64, 0#64)
  else if op = 3 then -- OP_CAP_ATTENUATE
    match capDecodeLiveHandle st a0 a1 with
    | some idx =>
      if (a2 &&& CAP_BAD_RIGHTS_MASK) == 0#64 then
        let sl := st.slots idx
        let newRights := capAttenuateRights sl.rights a2
        let st' : CapArenaState := {
          st with
          slots := setFinSlot st.slots idx { sl with rights := newRights }
        }
        (OS_OK, st', newRights, 0#64)
      else
        (ERR_CAP_DENIED, st, 0#64, 0#64)
    | none =>
      (ERR_CAP_DENIED, st, 0#64, 0#64)
  else if op = 4 then -- OP_CAP_REVOKE
    match capDecodeLiveHandle st a0 a1 with
    | some idx =>
      let sl := st.slots idx
      let bumpedEpoch := sl.epoch + 1#64
      let st' : CapArenaState := {
        st with
        activeCount := st.activeCount - 1#64
        slots := setFinSlot st.slots idx { sl with inUse := false, epoch := bumpedEpoch }
      }
      (OS_OK, st', 0#64, 0#64)
    | none =>
      (ERR_CAP_DENIED, st, 0#64, 0#64)
  else
    (ERR_CAP_INVALID_OP, st, 0#64, 0#64)

/-- **Theorem 1.1 (`os_cap_attenuate_monotone`)**:
For ALL `rights, mask : BitVec 64`, `attenuate(rights, mask)` can NEVER introduce
any bit that was not already set in `rights` (strict zero privilege escalation). -/
theorem os_cap_attenuate_monotone (rights mask : BitVec 64) :
    (capAttenuateRights rights mask &&& ~~~rights) = 0#64 := by
  exact bv64_and_not_self_zero rights mask

/-- **Theorem 1.2 (`os_cap_attenuate_step_no_escalation`)**:
Executing `OP_CAP_ATTENUATE` on any arena state either succeeds with strictly
attenuated rights `(rights' &&& ~~~oldRights) = 0#64` and `(rights' &&& CAP_BAD_RIGHTS_MASK) = 0#64`
(leaving all other slots untouched), or fails closed with `ERR_CAP_DENIED (-30)` leaving
the entire arena state unchanged. -/
theorem os_cap_attenuate_step_no_escalation
    (st : CapArenaState) (slotIdx epoch mask unused : BitVec 64) :
    let res := capArenaStep st OP_CAP_ATTENUATE slotIdx epoch mask unused
    (res.1 = OS_OK →
      ∃ (idx : Fin 32),
        slotIdx.toNat = idx.val ∧
        let oldR := (st.slots idx).rights
        let newR := (res.2.1.slots idx).rights
        (newR &&& ~~~oldR) = 0#64 ∧
        (newR &&& CAP_BAD_RIGHTS_MASK) = 0#64 ∧
        res.2.2.1 = newR ∧
        (∀ j : Fin 32, j ≠ idx → res.2.1.slots j = st.slots j)) ∧
    (res.1 ≠ OS_OK → res.1 = ERR_CAP_DENIED ∧ res.2.1 = st) := by
  dsimp only [capArenaStep]
  simp only [int_3_ne_1, int_3_ne_2, ↓reduceIte]
  cases hdec : capDecodeLiveHandle st slotIdx epoch with
  | none =>
    simp
  | some idx =>
    by_cases hmask : (mask &&& CAP_BAD_RIGHTS_MASK) == 0#64
    · simp only [hmask, ↓reduceIte]
      constructor
      · intro _
        rcases capDecodeLiveHandle_some hdec with ⟨hlt, hidxEq, _, _⟩
        refine ⟨idx, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hidxEq]
        · simp only [setFinSlot_same]
          exact os_cap_attenuate_monotone (st.slots idx).rights mask
        · simp only [setFinSlot_same, capAttenuateRights]
          have hm : (mask &&& CAP_BAD_RIGHTS_MASK) = 0#64 := eq_of_beq hmask
          calc
            (((st.slots idx).rights &&& mask) &&& CAP_BAD_RIGHTS_MASK)
                = ((mask &&& (st.slots idx).rights) &&& CAP_BAD_RIGHTS_MASK) := by
                  congr 1
                  apply BitVec.eq_of_getLsbD_eq
                  intro i hi
                  simp only [BitVec.getLsbD_and, Bool.and_comm]
            _ = 0#64 := bv64_and_eq_zero_of_mask hm
        · simp [setFinSlot_same]
        · intro j hne
          exact setFinSlot_ne st.slots _ hne
      · intro hne
        exact absurd rfl hne
    · simp [hmask]

/-- **Theorem 1.3 (`os_cap_revoke_invalidates_stale`)**:
After `REVOKE` succeeds on `(slotIdx, epoch)`, the revoked slot's epoch strictly advances
to `epoch + 1#64` (`≠ epoch`), `inUse` becomes `false`, and ANY subsequent `CHECK` using
the stale `epoch` fails closed with `ERR_CAP_DENIED (-30)` — even if the slot were later
re-marked `inUse = true` at the bumped epoch `epoch + 1#64`! -/
theorem os_cap_revoke_invalidates_stale
    (st : CapArenaState) (slotIdx epoch expScheme reqRights : BitVec 64)
    (hrev : (capArenaStep st OP_CAP_REVOKE slotIdx epoch 0#64 0#64).1 = OS_OK) :
    let st' := (capArenaStep st OP_CAP_REVOKE slotIdx epoch 0#64 0#64).2.1
    (∃ (idx : Fin 32),
      slotIdx.toNat = idx.val ∧
      (st'.slots idx).inUse = false ∧
      (st'.slots idx).epoch = epoch + 1#64 ∧
      (st'.slots idx).epoch ≠ epoch) ∧
    (capArenaStep st' OP_CAP_CHECK slotIdx epoch expScheme reqRights).1 = ERR_CAP_DENIED ∧
    (∀ (stReused : CapArenaState),
      (∀ (h : slotIdx.toNat < 32), (stReused.slots ⟨slotIdx.toNat, h⟩).epoch = epoch + 1#64) →
      (capArenaStep stReused OP_CAP_CHECK slotIdx epoch expScheme reqRights).1 = ERR_CAP_DENIED) := by
  dsimp only
  have hrev' : (capArenaStep st OP_CAP_REVOKE slotIdx epoch 0#64 0#64).1 = OS_OK := hrev
  unfold capArenaStep at hrev'
  simp only [int_4_ne_1, int_4_ne_2, int_4_ne_3, ↓reduceIte] at hrev'
  cases hdec : capDecodeLiveHandle st slotIdx epoch with
  | none =>
    rw [hdec] at hrev'
    simp at hrev'
  | some idx =>
    rcases capDecodeLiveHandle_some hdec with ⟨hlt, rfl, _hinUse, hepoch⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨slotIdx.toNat, hlt⟩, rfl, ?_, ?_, ?_⟩
      · simp [capArenaStep, hdec, setFinSlot_same]
      · simp [capArenaStep, hdec, setFinSlot_same, hepoch]
      · simp [capArenaStep, hdec, setFinSlot_same, hepoch]
    · have hst' :
          (capArenaStep st OP_CAP_REVOKE slotIdx epoch 0#64 0#64).2.1 =
          { st with
            activeCount := st.activeCount - 1#64
            slots := setFinSlot st.slots ⟨slotIdx.toNat, hlt⟩
              { st.slots ⟨slotIdx.toNat, hlt⟩ with inUse := false, epoch := (st.slots ⟨slotIdx.toNat, hlt⟩).epoch + 1#64 } } := by
        simp [capArenaStep, hdec]
      rw [hst']
      simp [capArenaStep, capDecodeLiveHandle, hlt, setFinSlot_same]
    · intro stReused hreusedEpoch
      have hne : (stReused.slots ⟨slotIdx.toNat, hlt⟩).epoch ≠ epoch := by
        rw [hreusedEpoch hlt]
        exact bv64_add_one_ne epoch
      have hbeqFalse : ((stReused.slots ⟨slotIdx.toNat, hlt⟩).epoch == epoch) = false :=
        beq_false_of_ne hne
      simp [capArenaStep, capDecodeLiveHandle, hlt, hbeqFalse]

/-- **Theorem 1.4 (`os_cap_check_read_only`)**:
`OP_CAP_CHECK` never mutates `CapArenaState`. -/
theorem os_cap_check_read_only (st : CapArenaState) (a0 a1 a2 a3 : BitVec 64) :
    (capArenaStep st OP_CAP_CHECK a0 a1 a2 a3).2.1 = st := by
  simp only [capArenaStep]
  split
  · contradiction
  · split
    · cases capDecodeLiveHandle st a0 a1 with
      | none => rfl
      | some idx =>
        dsimp only
        split <;> rfl
    · contradiction

/-! ============================================================================
    SECTION 2: Linear IPC Ring 16-Slot Ownership Conservation (`os_linear_ring_exec`)
    Matches `kernels/os/os_linear_ring.nssa` byte-for-byte.
    ============================================================================ -/

/-- Disjoint linear ownership states of a single 16-slot IPC ring descriptor. -/
inductive RingSlotState where
  | free    -- 0 = FREE
  | ownedTx -- 1 = OWNED_TX
  | ready   -- 2 = READY
  | ownedRx -- 3 = OWNED_RX
  deriving DecidableEq, Repr

/-- Exact wire tag encoding matching `os_linear_ring.nssa` line 20. -/
@[simp] def RingSlotState.toTag : RingSlotState → BitVec 64
  | .free    => 0#64
  | .ownedTx => 1#64
  | .ready   => 2#64
  | .ownedRx => 3#64

/-- **Theorem 2.1 (`os_linear_ring_slot_states_disjoint`)**:
The 4 linear slot states (`FREE`, `OWNED_TX`, `READY`, `OWNED_RX`) have strictly
disjoint wire tags `0, 1, 2, 3`. -/
theorem os_linear_ring_slot_states_disjoint (s1 s2 : RingSlotState)
    (h : s1.toTag = s2.toTag) : s1 = s2 := by
  cases s1 <;> cases s2 <;> simp at h <;> rfl

/-- Exact opcodes & error codes matching `os_linear_ring.nssa`. -/
abbrev OP_RING_ACQUIRE_TX : Int := 1
abbrev OP_RING_PUBLISH    : Int := 2
abbrev OP_RING_CONSUME_RX : Int := 3
abbrev OP_RING_RECYCLE    : Int := 4

abbrev ERR_RING_FULL       : Int := -1
abbrev ERR_RING_OWNERSHIP  : Int := -2
abbrev ERR_RING_EMPTY      : Int := -3
abbrev ERR_RING_INVALID_OP : Int := -4

/-- Single linear IPC ring slot (64 bytes LE in `%ring`). -/
structure RingSlot where
  state      : RingSlotState
  ownerSip   : BitVec 64
  schemeId   : BitVec 64
  payloadLen : BitVec 64
  payloadTag : BitVec 64
  deriving DecidableEq, Repr

/-- Empty `FREE` slot constant. -/
def emptyRingSlot : RingSlot :=
  { state := .free, ownerSip := 0#64, schemeId := 0#64, payloadLen := 0#64, payloadTag := 0#64 }

/-- Complete state of the 16-slot SPSC linear IPC ring. -/
structure LinearRingState where
  head           : Nat
  tail           : Nat
  countReady     : Nat
  totalPublished : Nat
  totalConsumed  : Nat
  slots          : Fin 16 → RingSlot

/-- Exact number of slots currently in `READY` state across all 16 slots. -/
def countReadySlots (slots : Fin 16 → RingSlot) : Nat :=
  (List.finRange 16).countP (fun i => (slots i).state == .ready)

/-- Initial empty ring state. -/
def initLinearRing : LinearRingState :=
  { head := 0, tail := 0, countReady := 0, totalPublished := 0, totalConsumed := 0,
    slots := fun _ => emptyRingSlot }

/-- **Linear IPC Ring 16-Slot Ownership Invariant (`LinearRingInv`)**:
- `head < 16` and `tail < 16`
- `countReady ≤ 16`
- `countReady == countReadySlots slots` (exact conservation of READY slots)
- Every slot is in one of the 4 disjoint linear ownership states `RingSlotState`. -/
structure LinearRingInv (st : LinearRingState) : Prop where
  head_lt  : st.head < 16
  tail_lt  : st.tail < 16
  count_le : st.countReady ≤ 16
  count_eq : st.countReady = countReadySlots st.slots

/-- Exact executable state-machine specification of `os_linear_ring_exec`:
returns `(rc, st', out0, out1, out2, out3)`. -/
def linearRingStep (st : LinearRingState) (op : Int)
    (a0 a1 a2 a3 a4 : BitVec 64) :
    Int × LinearRingState × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  if op = 1 then -- OP_RING_ACQUIRE_TX
    let sNat := st.tail % 16
    let s : Fin 16 := ⟨sNat, Nat.mod_lt _ (by decide)⟩
    let sl := st.slots s
    if (sl.state == .free) && decide (st.countReady < 16) then
      let st' : LinearRingState := {
        st with
        slots := setFinSlot st.slots s { sl with state := .ownedTx, ownerSip := a0 }
      }
      (OS_OK, st', BitVec.ofNat 64 sNat, 0#64, 0#64, 0#64)
    else
      (ERR_RING_FULL, st, 0#64, 0#64, 0#64, 0#64)
  else if op = 2 then -- OP_RING_PUBLISH
    if h : a0.toNat < 16 then
      let idx : Fin 16 := ⟨a0.toNat, h⟩
      let sl := st.slots idx
      if (sl.state == .ownedTx) && (sl.ownerSip == a1) &&
         (a0.toNat == st.tail % 16) && decide (st.countReady < 16) then
        let newSlot : RingSlot := {
          sl with
          state := .ready
          schemeId := a2
          payloadLen := a3
          payloadTag := a4
        }
        let st' : LinearRingState := {
          st with
          tail := (st.tail % 16 + 1) % 16
          countReady := st.countReady + 1
          totalPublished := st.totalPublished + 1
          slots := setFinSlot st.slots idx newSlot
        }
        (OS_OK, st', 0#64, 0#64, 0#64, 0#64)
      else
        (ERR_RING_OWNERSHIP, st, 0#64, 0#64, 0#64, 0#64)
    else
      (ERR_RING_OWNERSHIP, st, 0#64, 0#64, 0#64, 0#64)
  else if op = 3 then -- OP_RING_CONSUME_RX
    if st.countReady = 0 then
      (ERR_RING_EMPTY, st, 0#64, 0#64, 0#64, 0#64)
    else
      let hNat := st.head % 16
      let hIdx : Fin 16 := ⟨hNat, Nat.mod_lt _ (by decide)⟩
      let sl := st.slots hIdx
      if sl.state == .ready then
        let st' : LinearRingState := {
          st with
          head := (hNat + 1) % 16
          countReady := st.countReady - 1
          totalConsumed := st.totalConsumed + 1
          slots := setFinSlot st.slots hIdx { sl with state := .ownedRx, ownerSip := a0 }
        }
        (OS_OK, st', BitVec.ofNat 64 hNat, sl.schemeId, sl.payloadLen, sl.payloadTag)
      else
        (ERR_RING_OWNERSHIP, st, 0#64, 0#64, 0#64, 0#64)
  else if op = 4 then -- OP_RING_RECYCLE
    if h : a0.toNat < 16 then
      let idx : Fin 16 := ⟨a0.toNat, h⟩
      let sl := st.slots idx
      if (sl.state == .ownedRx) && (sl.ownerSip == a1) then
        let st' : LinearRingState := {
          st with
          slots := setFinSlot st.slots idx emptyRingSlot
        }
        (OS_OK, st', 0#64, 0#64, 0#64, 0#64)
      else
        (ERR_RING_OWNERSHIP, st, 0#64, 0#64, 0#64, 0#64)
    else
      (ERR_RING_OWNERSHIP, st, 0#64, 0#64, 0#64, 0#64)
  else
    (ERR_RING_INVALID_OP, st, 0#64, 0#64, 0#64, 0#64)

private theorem countReadySlots_update_nonready_to_nonready
    (slots : Fin 16 → RingSlot) (k : Fin 16) (v : RingSlot)
    (hold : (slots k).state ≠ .ready) (hnew : v.state ≠ .ready) :
    countReadySlots (setFinSlot slots k v) = countReadySlots slots := by
  unfold countReadySlots
  apply countP_congr_mem
  intro i _
  by_cases hik : i = k
  · subst hik
    simp [setFinSlot_same, beq_false_of_ne hold, beq_false_of_ne hnew]
  · simp [setFinSlot_ne slots v hik]

private theorem countReadySlots_update_nonready_to_ready
    (slots : Fin 16 → RingSlot) (k : Fin 16) (v : RingSlot)
    (hold : (slots k).state ≠ .ready) (hnew : v.state = .ready) :
    countReadySlots (setFinSlot slots k v) = countReadySlots slots + 1 := by
  unfold countReadySlots
  apply countP_update_false_to_true (List.finRange 16) (List.nodup_finRange 16) k (List.mem_finRange k)
  · simp [beq_false_of_ne hold]
  · simp [setFinSlot_same, hnew]
  · intro i hik
    simp [setFinSlot_ne slots v hik]

private theorem countReadySlots_update_ready_to_nonready
    (slots : Fin 16 → RingSlot) (k : Fin 16) (v : RingSlot)
    (hold : (slots k).state = .ready) (hnew : v.state ≠ .ready) :
    countReadySlots slots = countReadySlots (setFinSlot slots k v) + 1 := by
  unfold countReadySlots
  apply countP_update_true_to_false (List.finRange 16) (List.nodup_finRange 16) k (List.mem_finRange k)
  · simp [hold]
  · simp [setFinSlot_same, beq_false_of_ne hnew]
  · intro i hik
    simp [setFinSlot_ne slots v hik]

/-- **Theorem 2.2 (`os_linear_ring_init_inv`)**:
The initial empty 16-slot ring satisfies `LinearRingInv`. -/
theorem os_linear_ring_init_inv : LinearRingInv initLinearRing := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  decide

/-- **Theorem 2.3 (`os_linear_ring_step_preserves_invariant`)**:
ALL 4 ring transitions (`ACQUIRE_TX`, `PUBLISH`, `CONSUME_RX`, `RECYCLE`) and every
invalid/error path preserve `LinearRingInv` unconditionally! -/
theorem os_linear_ring_step_preserves_invariant
    (st : LinearRingState) (hinv : LinearRingInv st)
    (op : Int) (a0 a1 a2 a3 a4 : BitVec 64) :
    LinearRingInv (linearRingStep st op a0 a1 a2 a3 a4).2.1 := by
  unfold linearRingStep
  by_cases h1 : op = 1
  · simp only [h1, ↓reduceIte]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hfree, _hroom⟩
      refine ⟨hinv.head_lt, hinv.tail_lt, hinv.count_le, ?_⟩
      rw [hinv.count_eq]
      symm
      apply countReadySlots_update_nonready_to_nonready
      · rw [hfree]; intro h; cases h
      · intro h; cases h
    · exact hinv
  · simp only [h1, ↓reduceIte]
    by_cases h2 : op = 2
    · simp only [h2, ↓reduceIte]
      split
      · rename_i hlt
        split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨htx, _hown⟩, _hfifo⟩, hroom⟩
          dsimp only
          refine ⟨hinv.head_lt, Nat.mod_lt _ (by decide), by dsimp only; omega, ?_⟩
          rw [hinv.count_eq]
          symm
          apply countReadySlots_update_nonready_to_ready
          · rw [htx]; intro h; cases h
          · rfl
        · exact hinv
      · exact hinv
    · simp only [h2, ↓reduceIte]
      by_cases h3 : op = 3
      · simp only [h3, ↓reduceIte]
        by_cases hzero : st.countReady = 0
        · simp [hzero, hinv]
        · simp only [hzero, ↓reduceIte]
          split
          · rename_i hrdy
            simp only [beq_iff_eq] at hrdy
            have hdec : countReadySlots st.slots =
                countReadySlots (setFinSlot st.slots ⟨st.head % 16, Nat.mod_lt _ (by decide)⟩
                  { st.slots ⟨st.head % 16, Nat.mod_lt _ (by decide)⟩ with state := .ownedRx, ownerSip := a0 }) + 1 := by
              apply countReadySlots_update_ready_to_nonready
              · exact hrdy
              · intro h; cases h
            have hcntEq := hinv.count_eq
            have hcntLe := hinv.count_le
            dsimp only
            refine ⟨Nat.mod_lt _ (by decide), hinv.tail_lt, by dsimp only; omega, ?_⟩
            dsimp only
            rw [hcntEq, hdec, Nat.add_sub_cancel]
          · exact hinv
      · simp only [h3, ↓reduceIte]
        by_cases h4 : op = 4
        · simp only [h4, ↓reduceIte]
          split
          · rename_i hlt
            split
            · rename_i hcond
              simp only [Bool.and_eq_true, beq_iff_eq] at hcond
              rcases hcond with ⟨hrx, _hown⟩
              refine ⟨hinv.head_lt, hinv.tail_lt, hinv.count_le, ?_⟩
              rw [hinv.count_eq]
              symm
              apply countReadySlots_update_nonready_to_nonready
              · rw [hrx]; intro h; cases h
              · intro h; cases h
            · exact hinv
          · exact hinv
        · simp only [h4, ↓reduceIte]
          exact hinv

/-- **Theorem 2.4 (`os_linear_ring_no_double_consume`)**:
(1) Consuming from an empty ring (`countReady = 0`) fails closed with `ERR_RING_EMPTY (-3)`
    and leaves `st` unchanged.
(2) Consuming when the head slot is NOT `READY` (e.g., already `OWNED_RX` or `FREE` or `OWNED_TX`)
    fails closed with `ERR_RING_OWNERSHIP (-2)` and leaves `st` unchanged.
(3) Recycling or publishing a slot with the wrong owner fails closed with `ERR_RING_OWNERSHIP (-2)`
    and leaves `st` unchanged. -/
theorem os_linear_ring_no_double_consume
    (st : LinearRingState) (rxSip : BitVec 64) :
    (st.countReady = 0 →
      let res := linearRingStep st OP_RING_CONSUME_RX rxSip 0#64 0#64 0#64 0#64
      res.1 = ERR_RING_EMPTY ∧ res.2.1 = st) ∧
    (st.countReady ≠ 0 →
      (st.slots ⟨st.head % 16, Nat.mod_lt _ (by decide)⟩).state ≠ .ready →
      let res := linearRingStep st OP_RING_CONSUME_RX rxSip 0#64 0#64 0#64 0#64
      res.1 = ERR_RING_OWNERSHIP ∧ res.2.1 = st) ∧
    (∀ (idx : Fin 16) (wrongOwner : BitVec 64),
      (st.slots idx).ownerSip ≠ wrongOwner →
      let resRec := linearRingStep st OP_RING_RECYCLE (BitVec.ofNat 64 idx.val) wrongOwner 0#64 0#64 0#64
      let resPub := linearRingStep st OP_RING_PUBLISH (BitVec.ofNat 64 idx.val) wrongOwner 0#64 0#64 0#64
      resRec.1 = ERR_RING_OWNERSHIP ∧ resRec.2.1 = st ∧
      resPub.1 = ERR_RING_OWNERSHIP ∧ resPub.2.1 = st) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    simp [linearRingStep, hzero]
  · intro hnz hnotrdy
    have hrdyF : ((st.slots ⟨st.head % 16, Nat.mod_lt _ (by decide)⟩).state == .ready) = false :=
      beq_false_of_ne hnotrdy
    simp [linearRingStep, hnz, hrdyF]
  · intro idx wrongOwner hneOwn
    have htoNat : (BitVec.ofNat 64 idx.val).toNat = idx.val := by
      have hi := idx.isLt
      simp [BitVec.toNat_ofNat]
      omega
    have hownF : ((st.slots idx).ownerSip == wrongOwner) = false := beq_false_of_ne hneOwn
    have hlt : idx.val < 16 := idx.isLt
    have hfin : (⟨idx.val, hlt⟩ : Fin 16) = idx := Fin.eta idx hlt
    dsimp only [linearRingStep]
    simp only [int_4_ne_1, int_4_ne_2, int_4_ne_3, int_2_ne_1, htoNat, hlt, hfin, hownF,
               ↓reduceDIte, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, trivial⟩

/-- **Theorem 2.5 (`os_linear_ring_fail_no_mutation`)**:
No failing linear-ring operation ever mutates `LinearRingState`. -/
theorem os_linear_ring_fail_no_mutation
    (st : LinearRingState) (op : Int) (a0 a1 a2 a3 a4 : BitVec 64)
    (hfail : (linearRingStep st op a0 a1 a2 a3 a4).1 ≠ OS_OK) :
    (linearRingStep st op a0 a1 a2 a3 a4).2.1 = st := by
  unfold linearRingStep at hfail ⊢
  by_cases h1 : op = 1
  · simp only [h1, ↓reduceIte] at hfail ⊢
    by_cases hc : ((st.slots ⟨st.tail % 16, Nat.mod_lt _ (by decide)⟩).state == .free) && decide (st.countReady < 16)
    · simp [hc] at hfail
    · simp [hc]
  · simp only [h1, ↓reduceIte] at hfail ⊢
    by_cases h2 : op = 2
    · simp only [h2, ↓reduceIte] at hfail ⊢
      by_cases hlt : a0.toNat < 16
      · simp only [hlt, ↓reduceDIte] at hfail ⊢
        by_cases hc : ((st.slots ⟨a0.toNat, hlt⟩).state == .ownedTx) &&
            ((st.slots ⟨a0.toNat, hlt⟩).ownerSip == a1) &&
            (a0.toNat == st.tail % 16) && decide (st.countReady < 16)
        · simp [hc] at hfail
        · simp [hc]
      · simp [hlt]
    · simp only [h2, ↓reduceIte] at hfail ⊢
      by_cases h3 : op = 3
      · simp only [h3, ↓reduceIte] at hfail ⊢
        by_cases hz : st.countReady = 0
        · simp [hz]
        · simp only [hz, ↓reduceIte] at hfail ⊢
          by_cases hr : (st.slots ⟨st.head % 16, Nat.mod_lt _ (by decide)⟩).state == .ready
          · simp [hr] at hfail
          · simp [hr]
      · simp only [h3, ↓reduceIte] at hfail ⊢
        by_cases h4 : op = 4
        · simp only [h4, ↓reduceIte] at hfail ⊢
          by_cases hlt : a0.toNat < 16
          · simp only [hlt, ↓reduceDIte] at hfail ⊢
            by_cases hc : ((st.slots ⟨a0.toNat, hlt⟩).state == .ownedRx) &&
                ((st.slots ⟨a0.toNat, hlt⟩).ownerSip == a1)
            · simp [hc] at hfail
            · simp [hc]
          · simp [hlt]
        · simp only [h4, ↓reduceIte]

/-! ============================================================================
    SECTION 3: CAFS Crash-Safe Geometry & Fail-Closed Tamper Rejection (`os_cafs_engine_exec`)
    Matches `kernels/os/os_cafs_engine.nssa` byte-for-byte.
    ============================================================================ -/

/-- Exact CAFS superblock & geometry constants matching `os_cafs_engine.nssa`. -/
abbrev CAFS_MAGIC        : BitVec 64 := 0x534641434C424F4E#64 -- "NOBLCAFS" LE
abbrev CAFS_VERSION      : BitVec 64 := 1#64
abbrev CAFS_DATA_START   : BitVec 64 := 16#64
abbrev CAFS_MIN_SECTORS  : Nat := 64
abbrev CAFS_MAX_SECTORS  : Nat := 65536
abbrev CAFS_MAX_ENTRIES  : Nat := 32
abbrev CAFS_MAX_BYTE_LEN : Nat := 65536
abbrev CAFS_CKSUM_SALT   : BitVec 64 := 0x9E3779B97F4A7C15#64
abbrev CAFS_CKSUM_FOLD   : BitVec 64 := 0xCD7138FA3308334A#64

/-- Exact CAFS opcodes & error codes matching `os_cafs_engine.nssa`. -/
abbrev OP_CAFS_VALIDATE_SB   : Int := 1
abbrev OP_CAFS_ALLOC_COMMIT  : Int := 2
abbrev OP_CAFS_LOOKUP_VERIFY : Int := 3

abbrev ERR_CAFS_CORRUPT    : Int := -40
abbrev ERR_CAFS_NO_SPACE   : Int := -41
abbrev ERR_CAFS_DIR_FULL   : Int := -42
abbrev ERR_CAFS_NOT_FOUND  : Int := -43
abbrev ERR_CAFS_INVALID_OP : Int := -44

/-- **Theorem 3.1 (`os_cafs_folded_cksum_const_exact`)**:
The folded checksum constant `0xCD7138FA3308334A` in `os_cafs_engine.nssa` equals
`CAFS_MAGIC ^^^ 1 ^^^ 16 ^^^ CAFS_CKSUM_SALT` identically. -/
theorem os_cafs_folded_cksum_const_exact :
    CAFS_MAGIC ^^^ CAFS_VERSION ^^^ CAFS_DATA_START ^^^ CAFS_CKSUM_SALT = CAFS_CKSUM_FOLD := rfl

/-- CAFS 64-byte superblock (`w0..w7` at `%fs[0..64)`). -/
structure CafsSuperblock where
  magic        : BitVec 64
  version      : BitVec 64
  totalSectors : BitVec 64
  dataStart    : BitVec 64
  nextFree     : BitVec 64
  entryCount   : BitVec 64
  seqNo        : BitVec 64
  sbChecksum   : BitVec 64
  deriving DecidableEq, Repr

/-- Exact XOR checksum matching `os_cafs_engine.nssa` line 21. -/
def cafsExpectedChecksum (sb : CafsSuperblock) : BitVec 64 :=
  sb.magic ^^^ sb.version ^^^ sb.totalSectors ^^^ sb.dataStart ^^^
  sb.nextFree ^^^ sb.entryCount ^^^ sb.seqNo ^^^ CAFS_CKSUM_SALT

/-- Exact `SB_VALID` predicate matching `os_cafs_engine.nssa` lines 35-37 and 126-147. -/
def cafsSbValid (sb : CafsSuperblock) : Bool :=
  (sb.magic == CAFS_MAGIC) &&
  (sb.version == CAFS_VERSION) &&
  decide (64 ≤ sb.totalSectors.toNat) &&
  decide (sb.totalSectors.toNat ≤ 65536) &&
  (sb.dataStart == CAFS_DATA_START) &&
  decide (16 ≤ sb.nextFree.toNat) &&
  decide (sb.nextFree.toNat ≤ sb.totalSectors.toNat) &&
  decide (sb.entryCount.toNat ≤ 32) &&
  (sb.sbChecksum == cafsExpectedChecksum sb)

/-- CAFS 64-byte directory entry (`fs[64 + i*64 .. +64)`). -/
structure CafsEntry where
  used          : Bool
  nameHash      : BitVec 64
  startSector   : BitVec 64
  sectorCount   : BitVec 64
  byteLen       : BitVec 64
  contentHashLo : BitVec 64
  contentHashHi : BitVec 64
  entryVersion  : BitVec 64
  deriving DecidableEq, Repr

/-- Complete CAFS metadata block state (`superblock` + 32 directory entries). -/
structure CafsState where
  sb      : CafsSuperblock
  entries : Fin 32 → CafsEntry

/-- Exact sector count formula matching `os_cafs_engine.nssa` lines 223-226:
`max(1, ceil(byteLen / 512))` for `byteLen ≤ 65536`. -/
def cafsSectorsForBytes (byteLen : BitVec 64) : BitVec 64 :=
  let sz0 := byteLen + 511#64
  let sz1 := sz0 >>> 9
  let szZ := if byteLen == 0#64 then 1#64 else 0#64
  sz1 ||| szZ

private theorem cafsSectorsForBytes_bounds (byteLen : BitVec 64)
    (hlen : byteLen.toNat ≤ 65536) :
    1 ≤ (cafsSectorsForBytes byteLen).toNat ∧ (cafsSectorsForBytes byteLen).toNat ≤ 128 := by
  unfold cafsSectorsForBytes
  by_cases hz : byteLen = 0#64
  · subst hz
    decide
  · have hbeqF : (byteLen == 0#64) = false := beq_false_of_ne hz
    have hnz : byteLen.toNat ≠ 0 := by
      intro h0
      exact hz (BitVec.eq_of_toNat_eq h0)
    simp only [hbeqF, Bool.false_eq_true, ↓reduceIte, BitVec.or_zero]
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add]
    have h511 : (511#64 : BitVec 64).toNat = 511 := rfl
    rw [h511]
    have hmod : (byteLen.toNat + 511) % 2 ^ 64 = byteLen.toNat + 511 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hshift : (byteLen.toNat + 511) >>> 9 = (byteLen.toNat + 511) / 512 :=
      Nat.shiftRight_eq_div_pow _ _
    rw [hshift]
    omega

/-- Find lowest live directory entry matching `nameHash` (matches `os_cafs_engine.nssa` lines 150-167). -/
def cafsFindMatch (entries : Fin 32 → CafsEntry) (nameHash : BitVec 64) : Option (Fin 32) :=
  (List.finRange 32).find? (fun j => (entries j).used && ((entries j).nameHash == nameHash))

/-- Find lowest empty directory slot. -/
def cafsFindEmpty (entries : Fin 32 → CafsEntry) : Option (Fin 32) :=
  (List.finRange 32).find? (fun j => !(entries j).used)

/-- Exact executable state-machine specification of `os_cafs_engine_exec`:
returns `(rc, st', out0, out1, out2, out3)`. -/
def cafsStep (st : CafsState) (op : Int) (a0 a1 a2 a3 : BitVec 64) :
    Int × CafsState × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  if op = 1 then -- OP_CAFS_VALIDATE_SB
    if cafsSbValid st.sb then
      (OS_OK, st, 0#64, 0#64, 0#64, 0#64)
    else
      (ERR_CAFS_CORRUPT, st, 0#64, 0#64, 0#64, 0#64)
  else if op = 2 then -- OP_CAFS_ALLOC_COMMIT
    if cafsSbValid st.sb then
      let sects := cafsSectorsForBytes a1
      let nextEnd := st.sb.nextFree + sects
      if decide (a1.toNat ≤ 65536) && decide (nextEnd.toNat ≤ st.sb.totalSectors.toNat) then
        match cafsFindMatch st.entries a0 with
        | some idx =>
          let sq := st.sb.seqNo + 1#64
          let newEnt : CafsEntry := {
            used := true, nameHash := a0, startSector := st.sb.nextFree,
            sectorCount := sects, byteLen := a1, contentHashLo := a2,
            contentHashHi := a3, entryVersion := sq
          }
          let sbNoCk : CafsSuperblock := {
            st.sb with nextFree := nextEnd, seqNo := sq
          }
          let sb' : CafsSuperblock := { sbNoCk with sbChecksum := cafsExpectedChecksum sbNoCk }
          let st' : CafsState := { sb := sb', entries := setFinSlot st.entries idx newEnt }
          (OS_OK, st', BitVec.ofNat 64 idx.val, st.sb.nextFree, sects, 0#64)
        | none =>
          match cafsFindEmpty st.entries with
          | some idx =>
            if st.sb.entryCount.toNat < 32 then
              let sq := st.sb.seqNo + 1#64
              let ecNew := st.sb.entryCount + 1#64
              let newEnt : CafsEntry := {
                used := true, nameHash := a0, startSector := st.sb.nextFree,
                sectorCount := sects, byteLen := a1, contentHashLo := a2,
                contentHashHi := a3, entryVersion := sq
              }
              let sbNoCk : CafsSuperblock := {
                st.sb with nextFree := nextEnd, entryCount := ecNew, seqNo := sq
              }
              let sb' : CafsSuperblock := { sbNoCk with sbChecksum := cafsExpectedChecksum sbNoCk }
              let st' : CafsState := { sb := sb', entries := setFinSlot st.entries idx newEnt }
              (OS_OK, st', BitVec.ofNat 64 idx.val, st.sb.nextFree, sects, 0#64)
            else
              (ERR_CAFS_DIR_FULL, st, 0#64, 0#64, 0#64, 0#64)
          | none =>
            (ERR_CAFS_DIR_FULL, st, 0#64, 0#64, 0#64, 0#64)
      else
        (ERR_CAFS_NO_SPACE, st, 0#64, 0#64, 0#64, 0#64)
    else
      (ERR_CAFS_CORRUPT, st, 0#64, 0#64, 0#64, 0#64)
  else if op = 3 then -- OP_CAFS_LOOKUP_VERIFY
    if cafsSbValid st.sb then
      match cafsFindMatch st.entries a0 with
      | some idx =>
        let ent := st.entries idx
        let r4 := st.sb.nextFree - 16#64
        let lCok := BitVec.ule ent.sectorCount r4
        let lLim := r4 - ent.sectorCount
        let lSok := BitVec.ule (ent.startSector - 16#64) lLim
        let geomOk := lCok && lSok
        let hashOk :=
          if a3 != 0#64 then
            ((ent.contentHashLo ^^^ a1) ||| (ent.contentHashHi ^^^ a2)) == 0#64
          else
            true
        if geomOk && hashOk then
          (OS_OK, st, ent.startSector, ent.sectorCount, ent.byteLen, BitVec.ofNat 64 idx.val)
        else
          (ERR_CAFS_CORRUPT, st, 0#64, 0#64, 0#64, 0#64)
      | none =>
        (ERR_CAFS_NOT_FOUND, st, 0#64, 0#64, 0#64, 0#64)
    else
      (ERR_CAFS_CORRUPT, st, 0#64, 0#64, 0#64, 0#64)
  else
    (ERR_CAFS_INVALID_OP, st, 0#64, 0#64, 0#64, 0#64)

private theorem cafsSbValid_parts {sb : CafsSuperblock} (h : cafsSbValid sb = true) :
    sb.magic = CAFS_MAGIC ∧
    sb.version = CAFS_VERSION ∧
    64 ≤ sb.totalSectors.toNat ∧
    sb.totalSectors.toNat ≤ 65536 ∧
    sb.dataStart = CAFS_DATA_START ∧
    16 ≤ sb.nextFree.toNat ∧
    sb.nextFree.toNat ≤ sb.totalSectors.toNat ∧
    sb.entryCount.toNat ≤ 32 ∧
    sb.sbChecksum = cafsExpectedChecksum sb := by
  unfold cafsSbValid at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **Theorem 3.2 (`os_cafs_alloc_within_bounds`)**:
For ALL valid superblocks and ALL allocation requests, `ALLOC_COMMIT` strictly maintains:
- `cafsSbValid st'.sb = true` (valid geometry + exact recomputed checksum),
- `16 ≤ st'.sb.nextFree.toNat ≤ st'.sb.totalSectors.toNat ≤ 65536`,
- `st.sb.nextFree.toNat ≤ st'.sb.nextFree.toNat` (append-only monotonicity!),
- and on success (`rc = 0`), `st.sb.nextFree.toNat < st'.sb.nextFree.toNat`. -/
theorem os_cafs_alloc_within_bounds
    (st : CafsState) (hvalid : cafsSbValid st.sb = true)
    (nameHash byteLen hLo hHi : BitVec 64) :
    let res := cafsStep st OP_CAFS_ALLOC_COMMIT nameHash byteLen hLo hHi
    let sb' := res.2.1.sb
    cafsSbValid sb' = true ∧
    16 ≤ sb'.nextFree.toNat ∧
    sb'.nextFree.toNat ≤ sb'.totalSectors.toNat ∧
    sb'.totalSectors.toNat ≤ 65536 ∧
    st.sb.nextFree.toNat ≤ sb'.nextFree.toNat ∧
    (res.1 = OS_OK → st.sb.nextFree.toNat < sb'.nextFree.toNat) := by
  rcases cafsSbValid_parts hvalid with ⟨hmag, hver, htsLo, htsHi, hds, hnfLo, hnfHi, hec, _hck⟩
  dsimp only [cafsStep]
  simp only [int_2_ne_1, hvalid, ↓reduceIte]
  by_cases hfit : decide (byteLen.toNat ≤ 65536) &&
      decide ((st.sb.nextFree + cafsSectorsForBytes byteLen).toNat ≤ st.sb.totalSectors.toNat)
  · simp only [hfit, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
    rcases hfit with ⟨hlen, hendLe⟩
    rcases cafsSectorsForBytes_bounds byteLen hlen with ⟨hsLo, hsHi⟩
    have haddNoWrap :
        (st.sb.nextFree + cafsSectorsForBytes byteLen).toNat =
        st.sb.nextFree.toNat + (cafsSectorsForBytes byteLen).toNat := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by omega)
    cases hmatch : cafsFindMatch st.entries nameHash with
    | some idx =>
      dsimp only
      refine ⟨?_, by omega, by omega, htsHi, by omega, fun _ => by omega⟩
      unfold cafsSbValid cafsExpectedChecksum
      simp only [hmag, hver, hds, beq_self_eq_true, Bool.true_and, Bool.and_true,
                 Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨htsLo, htsHi⟩, by omega⟩, by omega⟩, hec⟩
    | none =>
      cases hempty : cafsFindEmpty st.entries with
      | none =>
        dsimp only
        refine ⟨hvalid, hnfLo, hnfHi, htsHi, Nat.le_refl _, ?_⟩
        intro hok
        simp at hok
      | some idx =>
        by_cases hecLt : st.sb.entryCount.toNat < 32
        · simp only [hecLt, ↓reduceIte]
          have hecAdd : (st.sb.entryCount + 1#64).toNat = st.sb.entryCount.toNat + 1 := by
            rw [BitVec.toNat_add]
            have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
            rw [h1]
            exact Nat.mod_eq_of_lt (by omega)
          refine ⟨?_, by omega, by omega, htsHi, by omega, fun _ => by omega⟩
          unfold cafsSbValid cafsExpectedChecksum
          simp only [hmag, hver, hds, beq_self_eq_true, Bool.true_and, Bool.and_true,
                     Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨⟨htsLo, htsHi⟩, by omega⟩, by omega⟩, by omega⟩
        · simp only [hecLt, ↓reduceIte]
          refine ⟨hvalid, hnfLo, hnfHi, htsHi, Nat.le_refl _, ?_⟩
          intro hok
          simp at hok
  · simp only [hfit, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hvalid, hnfLo, hnfHi, htsHi, Nat.le_refl _, ?_⟩
    intro hok
    simp at hok

/-- **Theorem 3.3 (`os_cafs_tamper_fails_closed`)**:
Any 1-bit flip (`bitIdx < 64`) in EITHER `contentHashLo` OR `contentHashHi` causes
`LOOKUP_VERIFY` (with `verifyFlag ≠ 0#64`) to fail closed with `ERR_CAFS_CORRUPT (-40)`! -/
theorem os_cafs_tamper_fails_closed
    (st : CafsState) (nameHash verifyFlag : BitVec 64)
    (idx : Fin 32)
    (hmatch : cafsFindMatch st.entries nameHash = some idx)
    (hverify : verifyFlag ≠ 0#64)
    (bitIdx : Nat) (hbit : bitIdx < 64) :
    let ent := st.entries idx
    let tamperedLo := ent.contentHashLo ^^^ (1#64 <<< bitIdx)
    let tamperedHi := ent.contentHashHi ^^^ (1#64 <<< bitIdx)
    (cafsStep st OP_CAFS_LOOKUP_VERIFY nameHash tamperedLo ent.contentHashHi verifyFlag).1 = ERR_CAFS_CORRUPT ∧
    (cafsStep st OP_CAFS_LOOKUP_VERIFY nameHash ent.contentHashLo tamperedHi verifyFlag).1 = ERR_CAFS_CORRUPT := by
  have hvNe : (verifyFlag != 0#64) = true := bne_iff_ne.mpr hverify
  have hloNe : (st.entries idx).contentHashLo ≠ (st.entries idx).contentHashLo ^^^ (1#64 <<< bitIdx) :=
    (bv64_flip_bit_ne (st.entries idx).contentHashLo bitIdx hbit).symm
  have hhiNe : (st.entries idx).contentHashHi ≠ (st.entries idx).contentHashHi ^^^ (1#64 <<< bitIdx) :=
    (bv64_flip_bit_ne (st.entries idx).contentHashHi bitIdx hbit).symm
  have hdiffLo :
      (((st.entries idx).contentHashLo ^^^ ((st.entries idx).contentHashLo ^^^ (1#64 <<< bitIdx))) |||
       ((st.entries idx).contentHashHi ^^^ (st.entries idx).contentHashHi)) ≠ 0#64 :=
    bv64_or_ne_zero_left (bv64_xor_ne_zero_of_ne hloNe)
  have hdiffHi :
      (((st.entries idx).contentHashLo ^^^ (st.entries idx).contentHashLo) |||
       ((st.entries idx).contentHashHi ^^^ ((st.entries idx).contentHashHi ^^^ (1#64 <<< bitIdx)))) ≠ 0#64 :=
    bv64_or_ne_zero_right (bv64_xor_ne_zero_of_ne hhiNe)
  have hbeqLo :
      ((((st.entries idx).contentHashLo ^^^ ((st.entries idx).contentHashLo ^^^ (1#64 <<< bitIdx))) |||
        ((st.entries idx).contentHashHi ^^^ (st.entries idx).contentHashHi)) == 0#64) = false :=
    beq_false_of_ne hdiffLo
  have hbeqHi :
      ((((st.entries idx).contentHashLo ^^^ (st.entries idx).contentHashLo) |||
        ((st.entries idx).contentHashHi ^^^ ((st.entries idx).contentHashHi ^^^ (1#64 <<< bitIdx)))) == 0#64) = false :=
    beq_false_of_ne hdiffHi
  constructor
  · dsimp only [cafsStep]
    simp only [int_3_ne_1, int_3_ne_2, ↓reduceIte]
    cases hsb : cafsSbValid st.sb
    · rfl
    · simp only [hmatch, hvNe, hbeqLo, ↓reduceIte, Bool.and_false, Bool.false_eq_true]
  · dsimp only [cafsStep]
    simp only [int_3_ne_1, int_3_ne_2, ↓reduceIte]
    cases hsb : cafsSbValid st.sb
    · rfl
    · simp only [hmatch, hvNe, hbeqHi, ↓reduceIte, Bool.and_false, Bool.false_eq_true]

/-- **Theorem 3.4 (`os_cafs_corrupt_sb_fails_closed`)**:
Whenever the superblock is invalid (`cafsSbValid st.sb = false`), `VALIDATE_SB`,
`ALLOC_COMMIT`, and `LOOKUP_VERIFY` all fail closed with `ERR_CAFS_CORRUPT (-40)`
without mutating `st`. -/
theorem os_cafs_corrupt_sb_fails_closed
    (st : CafsState) (hbad : cafsSbValid st.sb = false) (a0 a1 a2 a3 : BitVec 64) :
    (cafsStep st OP_CAFS_VALIDATE_SB a0 a1 a2 a3).1 = ERR_CAFS_CORRUPT ∧
    (cafsStep st OP_CAFS_VALIDATE_SB a0 a1 a2 a3).2.1 = st ∧
    (cafsStep st OP_CAFS_ALLOC_COMMIT a0 a1 a2 a3).1 = ERR_CAFS_CORRUPT ∧
    (cafsStep st OP_CAFS_ALLOC_COMMIT a0 a1 a2 a3).2.1 = st ∧
    (cafsStep st OP_CAFS_LOOKUP_VERIFY a0 a1 a2 a3).1 = ERR_CAFS_CORRUPT ∧
    (cafsStep st OP_CAFS_LOOKUP_VERIFY a0 a1 a2 a3).2.1 = st := by
  simp [cafsStep, hbad]

/-! ============================================================================
    SECTION 4: SIP Hot-Swap Subsumption & No-Split-Brain Linear Migration (`os_sip_exec_step`)
    Matches `kernels/os/os_sip_exec.nssa` byte-for-byte.
    ============================================================================ -/

/-- Exact SIP run-state tags matching `os_sip_exec.nssa` line 23. -/
abbrev SIP_STATE_EMPTY         : BitVec 64 := 0#64
abbrev SIP_STATE_RUNNING       : BitVec 64 := 1#64
abbrev SIP_STATE_FROZEN        : BitVec 64 := 2#64
abbrev SIP_STATE_TRANSFERRED   : BitVec 64 := 3#64
abbrev SIP_STATE_ACTIVE_REMOTE : BitVec 64 := 4#64

/-- Exact SIP resource bounds, opcodes & error codes matching `os_sip_exec.nssa`. -/
abbrev SIP_CAP_ALL    : BitVec 64 := 0x1F#64
abbrev SIP_MAX_KSLOTS : Nat := 16
abbrev SIP_MAX_STACK  : Nat := 16384
abbrev SIP_MAX_BUDGET : Nat := 1000000

abbrev OP_SIP_ADMIT_SPAWN : Int := 1
abbrev OP_SIP_CHECK_STEP  : Int := 2
abbrev OP_SIP_HOTSWAP     : Int := 3
abbrev OP_SIP_MIGRATE     : Int := 4

abbrev ERR_EXEC_UNVERIFIED_HASH    : Int := -10
abbrev ERR_CONTRACT_INVALID        : Int := -11
abbrev ERR_EXEC_POOL_FULL          : Int := -12
abbrev ERR_SIP_NOT_FOUND           : Int := -15
abbrev ERR_SIP_NOT_RUNNING         : Int := -16
abbrev ERR_SIP_TRANSFERRED         : Int := -17
abbrev ERR_STEP_BUDGET_EXCEEDED    : Int := -18
abbrev ERR_HOTSWAP_ESCALATION      : Int := -19
abbrev ERR_INVALID_MIGRATION_STATE : Int := -20
abbrev ERR_SIP_BAD_ARGS            : Int := -44

/-- SIP resource & capability contract `(caps, maxStack, stepBudget)`. -/
structure SipContract where
  caps       : BitVec 64
  maxStack   : BitVec 64
  stepBudget : BitVec 64
  deriving DecidableEq, Repr

/-- **Directional Subsumption (`cNew ⊑ cOld`)**:
`caps_new ⊆ caps_old ∧ stack_new ≤ stack_old ∧ budget_new ≤ budget_old`. -/
def sipSubsumes (cNew cOld : SipContract) : Prop :=
  (cNew.caps &&& cOld.caps) = cNew.caps ∧
  cNew.maxStack.toNat ≤ cOld.maxStack.toNat ∧
  cNew.stepBudget.toNat ≤ cOld.stepBudget.toNat

/-- Computable hot-swap admissibility check matching `os_sip_exec.nssa` lines 211-217:
requires `new_caps ≤ 0x1F`, `new_caps ⊆ old_caps`, `1 ≤ new_stack ≤ old_stack`,
`1 ≤ new_budget ≤ old_budget`. -/
def sipHotswapAllowedB (cNew cOld : SipContract) : Bool :=
  decide (cNew.caps.toNat ≤ 0x1F) &&
  ((cNew.caps &&& cOld.caps) == cNew.caps) &&
  decide (1 ≤ cNew.maxStack.toNat) && decide (cNew.maxStack.toNat ≤ cOld.maxStack.toNat) &&
  decide (1 ≤ cNew.stepBudget.toNat) && decide (cNew.stepBudget.toNat ≤ cOld.stepBudget.toNat)

/-- Single dynamic SIP slot (128 bytes LE in `%table`). -/
structure SipSlot where
  inUse         : Bool
  runState      : BitVec 64
  kernelSlotId  : BitVec 64
  codeHashLo    : BitVec 64
  codeHashHi    : BitVec 64
  requiredCaps  : BitVec 64
  maxStackBytes : BitVec 64
  stepBudget    : BitVec 64
  worldState0   : BitVec 64
  worldSteps    : BitVec 64
  deriving DecidableEq, Repr

/-- Extract the active `SipContract` of a slot. -/
def SipSlot.contract (sl : SipSlot) : SipContract :=
  { caps := sl.requiredCaps, maxStack := sl.maxStackBytes, stepBudget := sl.stepBudget }

/-- Complete 4-slot SIP table state (`%table`). -/
structure SipTableState where
  verifiedSlotCount  : BitVec 64
  activeDynamicSips  : BitVec 64
  totalHotswaps      : BitVec 64
  totalMigrationsOut : BitVec 64
  slots              : Fin 4 → SipSlot

/-- Exact executable state-machine specification of `os_sip_exec_step`:
returns `(rc, st', outSteps)`. -/
def sipExecStep (st : SipTableState) (op : Int)
    (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64) :
    Int × SipTableState × BitVec 64 :=
  if op = 1 then -- OP_SIP_ADMIT_SPAWN
    if h : r0.toNat < 4 then
      let idx : Fin 4 := ⟨r0.toNat, h⟩
      let sl := st.slots idx
      if !sl.inUse then
        if decide (r1.toNat < st.verifiedSlotCount.toNat) && decide (r1.toNat < SIP_MAX_KSLOTS) then
          if decide (r4.toNat ≤ 0x1F) &&
             decide (1 ≤ r5.toNat) && decide (r5.toNat ≤ SIP_MAX_STACK) &&
             decide (1 ≤ r6.toNat) && decide (r6.toNat ≤ SIP_MAX_BUDGET) then
            let newSlot : SipSlot := {
              inUse := true, runState := SIP_STATE_RUNNING, kernelSlotId := r1,
              codeHashLo := r2, codeHashHi := r3, requiredCaps := r4,
              maxStackBytes := r5, stepBudget := r6, worldState0 := r7, worldSteps := 0#64
            }
            let st' : SipTableState := {
              st with
              activeDynamicSips := st.activeDynamicSips + 1#64
              slots := setFinSlot st.slots idx newSlot
            }
            (OS_OK, st', 0#64)
          else
            (ERR_CONTRACT_INVALID, st, 0#64)
        else
          (ERR_EXEC_UNVERIFIED_HASH, st, 0#64)
      else
        (ERR_EXEC_POOL_FULL, st, 0#64)
    else
      (ERR_SIP_NOT_FOUND, st, 0#64)
  else if op = 2 then -- OP_SIP_CHECK_STEP
    if h : r0.toNat < 4 then
      let idx : Fin 4 := ⟨r0.toNat, h⟩
      let sl := st.slots idx
      if sl.inUse then
        if sl.runState == SIP_STATE_TRANSFERRED then
          (ERR_SIP_TRANSFERRED, st, 0#64)
        else if sl.runState == SIP_STATE_RUNNING then
          if sl.worldSteps.toNat < sl.stepBudget.toNat then
            let steps1 := sl.worldSteps + 1#64
            let newSlot : SipSlot := { sl with worldState0 := r1, worldSteps := steps1 }
            let st' : SipTableState := { st with slots := setFinSlot st.slots idx newSlot }
            (OS_OK, st', steps1)
          else
            (ERR_STEP_BUDGET_EXCEEDED, st, 0#64)
        else
          (ERR_SIP_NOT_RUNNING, st, 0#64)
      else
        (ERR_SIP_NOT_FOUND, st, 0#64)
    else
      (ERR_SIP_NOT_FOUND, st, 0#64)
  else if op = 3 then -- OP_SIP_HOTSWAP
    if h : r0.toNat < 4 then
      let idx : Fin 4 := ⟨r0.toNat, h⟩
      let sl := st.slots idx
      if sl.inUse then
        if sl.runState == SIP_STATE_TRANSFERRED then
          (ERR_SIP_TRANSFERRED, st, 0#64)
        else if sl.runState == SIP_STATE_RUNNING then
          if decide (r1.toNat < st.verifiedSlotCount.toNat) && decide (r1.toNat < SIP_MAX_KSLOTS) then
            let cNew : SipContract := { caps := r4, maxStack := r5, stepBudget := r6 }
            if sipHotswapAllowedB cNew sl.contract then
              let newSlot : SipSlot := {
                sl with
                kernelSlotId := r1, codeHashLo := r2, codeHashHi := r3,
                requiredCaps := r4, maxStackBytes := r5, stepBudget := r6
              }
              let st' : SipTableState := {
                st with
                totalHotswaps := st.totalHotswaps + 1#64
                slots := setFinSlot st.slots idx newSlot
              }
              (OS_OK, st', 0#64)
            else
              (ERR_HOTSWAP_ESCALATION, st, 0#64)
          else
            (ERR_EXEC_UNVERIFIED_HASH, st, 0#64)
        else
          (ERR_SIP_NOT_RUNNING, st, 0#64)
      else
        (ERR_SIP_NOT_FOUND, st, 0#64)
    else
      (ERR_SIP_NOT_FOUND, st, 0#64)
  else if op = 4 then -- OP_SIP_MIGRATE
    if h : r0.toNat < 4 then
      let idx : Fin 4 := ⟨r0.toNat, h⟩
      let sl := st.slots idx
      if sl.inUse then
        if sl.runState == SIP_STATE_TRANSFERRED then
          (ERR_SIP_TRANSFERRED, st, 0#64)
        else
          let isFreeze   := (sl.runState == SIP_STATE_RUNNING) && (r1 == SIP_STATE_FROZEN)
          let isTransfer := (sl.runState == SIP_STATE_FROZEN)  && (r1 == SIP_STATE_TRANSFERRED)
          let isAbort    := (sl.runState == SIP_STATE_FROZEN)  && (r1 == SIP_STATE_RUNNING)
          if isFreeze || isTransfer || isAbort then
            let newSlot : SipSlot := { sl with runState := r1 }
            let st' : SipTableState := {
              st with
              totalMigrationsOut := if isTransfer then st.totalMigrationsOut + 1#64 else st.totalMigrationsOut
              slots := setFinSlot st.slots idx newSlot
            }
            (OS_OK, st', 0#64)
          else
            (ERR_INVALID_MIGRATION_STATE, st, 0#64)
      else
        (ERR_SIP_NOT_FOUND, st, 0#64)
    else
      (ERR_SIP_NOT_FOUND, st, 0#64)
  else
    (ERR_SIP_BAD_ARGS, st, 0#64)

/-- Finite trace of migration transitions on a SIP table. -/
def os_sip_migrate_trace (st : SipTableState) (slotIdx : BitVec 64)
    (targets : List (BitVec 64)) : SipTableState :=
  targets.foldl (fun cur tgt => (sipExecStep cur OP_SIP_MIGRATE slotIdx tgt 0#64 0#64 0#64 0#64 0#64 0#64).2.1) st

/-- Arbitrary SIP engine command for full multi-operation trace proofs. -/
structure SipCmd where
  op : Int
  r0 : BitVec 64
  r1 : BitVec 64
  r2 : BitVec 64
  r3 : BitVec 64
  r4 : BitVec 64
  r5 : BitVec 64
  r6 : BitVec 64
  r7 : BitVec 64

/-- Finite trace of arbitrary SIP operations (`ADMIT_SPAWN`, `CHECK_STEP`, `HOTSWAP`, `MIGRATE`). -/
def os_sip_any_op_trace (st : SipTableState) (cmds : List SipCmd) : SipTableState :=
  cmds.foldl (fun cur c => (sipExecStep cur c.op c.r0 c.r1 c.r2 c.r3 c.r4 c.r5 c.r6 c.r7).2.1) st

/-- **Theorem 4.1 (`os_sip_hotswap_subsumption_refl`)**:
Directional subsumption `c ⊑ c` is reflexive. -/
theorem os_sip_hotswap_subsumption_refl (c : SipContract) : sipSubsumes c c := by
  exact ⟨BitVec.and_self, Nat.le_refl _, Nat.le_refl _⟩

/-- **Theorem 4.2 (`os_sip_hotswap_subsumption_trans`)**:
Directional subsumption `c_new ⊑ c_old` is transitive across arbitrary chains of hot-swaps! -/
theorem os_sip_hotswap_subsumption_trans {c3 c2 c1 : SipContract}
    (h32 : sipSubsumes c3 c2) (h21 : sipSubsumes c2 c1) : sipSubsumes c3 c1 := by
  exact ⟨bv64_and_subset_trans h32.1 h21.1,
         Nat.le_trans h32.2.1 h21.2.1,
         Nat.le_trans h32.2.2 h21.2.2⟩

/-- **Theorem 4.3 (`os_sip_hotswap_escalation_rejected`)**:
Any capability/stack/budget escalation on a live `RUNNING` SIP with verified `newKsid`
fails closed with `ERR_HOTSWAP_ESCALATION (-19)` and leaves `st` completely unchanged;
and whenever `HOTSWAP` succeeds (`rc = 0`), `c_new ⊑ c_old` holds! -/
theorem os_sip_hotswap_escalation_rejected
    (st : SipTableState) (idx : Fin 4)
    (newKsid newHlo newHhi newCaps newStack newBudget : BitVec 64)
    (huse : (st.slots idx).inUse = true)
    (hrun : (st.slots idx).runState = SIP_STATE_RUNNING)
    (hks1 : newKsid.toNat < st.verifiedSlotCount.toNat)
    (hks2 : newKsid.toNat < SIP_MAX_KSLOTS) :
    let slotIdx := BitVec.ofNat 64 idx.val
    let cNew : SipContract := { caps := newCaps, maxStack := newStack, stepBudget := newBudget }
    let res := sipExecStep st OP_SIP_HOTSWAP slotIdx newKsid newHlo newHhi newCaps newStack newBudget 0#64
    (¬ sipSubsumes cNew (st.slots idx).contract →
      res.1 = ERR_HOTSWAP_ESCALATION ∧ res.2.1 = st) ∧
    (res.1 = OS_OK → sipSubsumes cNew (st.slots idx).contract) := by
  have hlt : (BitVec.ofNat 64 idx.val).toNat < 4 := by
    have hi := idx.isLt
    simp [BitVec.toNat_ofNat]
    omega
  have hfin : (⟨(BitVec.ofNat 64 idx.val).toNat, hlt⟩ : Fin 4) = idx := by
    apply Fin.ext
    have hi := idx.isLt
    simp [BitVec.toNat_ofNat]
    omega
  have hnotXfer : (SIP_STATE_RUNNING == SIP_STATE_TRANSFERRED) = false := by decide
  have hksOk : (decide (newKsid.toNat < st.verifiedSlotCount.toNat) && decide (newKsid.toNat < SIP_MAX_KSLOTS)) = true := by
    simp [hks1, hks2]
  dsimp only
  simp only [sipExecStep, int_3_ne_1, int_3_ne_2, hlt, hfin, huse, hrun, hnotXfer, hksOk,
             beq_self_eq_true, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
  constructor
  · intro hnotSub
    have hallowFalse : sipHotswapAllowedB { caps := newCaps, maxStack := newStack, stepBudget := newBudget }
        (st.slots idx).contract = false := by
      cases hall : sipHotswapAllowedB { caps := newCaps, maxStack := newStack, stepBudget := newBudget }
          (st.slots idx).contract
      · rfl
      · exfalso
        apply hnotSub
        unfold sipHotswapAllowedB at hall
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
        exact ⟨hall.1.1.1.1.2, hall.1.1.2, hall.2⟩
    simp [hallowFalse]
  · intro hok
    cases hall : sipHotswapAllowedB { caps := newCaps, maxStack := newStack, stepBudget := newBudget }
        (st.slots idx).contract
    · simp [hall] at hok
    · unfold sipHotswapAllowedB at hall
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hall
      exact ⟨hall.1.1.1.1.2, hall.1.1.2, hall.2⟩

/-- **Theorem 4.4 (`os_sip_hotswap_preserves_world`)**:
`OP_SIP_HOTSWAP` preserves `(worldState0, worldSteps)` identically on EVERY slot
(whether the hot-swap succeeds or fails)! -/
theorem os_sip_hotswap_preserves_world
    (st : SipTableState) (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64) (j : Fin 4) :
    let st' := (sipExecStep st OP_SIP_HOTSWAP r0 r1 r2 r3 r4 r5 r6 r7).2.1
    (st'.slots j).worldState0 = (st.slots j).worldState0 ∧
    (st'.slots j).worldSteps = (st.slots j).worldSteps := by
  dsimp only [sipExecStep]
  simp only [show (3 : Int) ≠ 1 by decide, show (3 : Int) ≠ 2 by decide, ↓reduceIte]
  split
  · rename_i hlt
    split
    · split
      · exact ⟨rfl, rfl⟩
      · split
        · split
          · split
            · by_cases hjeq : j = ⟨r0.toNat, hlt⟩
              · subst hjeq; simp [setFinSlot_same]
              · simp [setFinSlot_ne st.slots _ hjeq]
            · exact ⟨rfl, rfl⟩
          · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- Helper: once slot `idx` is live (`inUse = true`) and `runState = TRANSFERRED`,
NO single `sipExecStep` (of ANY op, on ANY slot) can ever alter `inUse` or `runState` of `idx`. -/
private theorem sipExecStep_preserves_transferred
    (st : SipTableState) (idx : Fin 4)
    (huse : (st.slots idx).inUse = true)
    (hxfer : (st.slots idx).runState = SIP_STATE_TRANSFERRED)
    (op : Int) (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 64) :
    let st' := (sipExecStep st op r0 r1 r2 r3 r4 r5 r6 r7).2.1
    (st'.slots idx).inUse = true ∧ (st'.slots idx).runState = SIP_STATE_TRANSFERRED := by
  dsimp only
  unfold sipExecStep
  by_cases h1 : op = 1
  · simp only [h1, ↓reduceIte]
    split
    · rename_i hlt
      by_cases hsame : (⟨r0.toNat, hlt⟩ : Fin 4) = idx
      · rw [hsame, huse]; simp [huse, hxfer]
      · split
        · split
          · split
            · simp [setFinSlot_ne st.slots _ (Ne.symm hsame), huse, hxfer]
            · exact ⟨huse, hxfer⟩
          · exact ⟨huse, hxfer⟩
        · exact ⟨huse, hxfer⟩
    · exact ⟨huse, hxfer⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : op = 2
    · simp only [h2, ↓reduceIte]
      split
      · rename_i hlt
        by_cases hsame : (⟨r0.toNat, hlt⟩ : Fin 4) = idx
        · rw [hsame, huse, hxfer]; simp [huse, hxfer]
        · split
          · split
            · exact ⟨huse, hxfer⟩
            · split
              · split
                · simp [setFinSlot_ne st.slots _ (Ne.symm hsame), huse, hxfer]
                · exact ⟨huse, hxfer⟩
              · exact ⟨huse, hxfer⟩
          · exact ⟨huse, hxfer⟩
      · exact ⟨huse, hxfer⟩
    · simp only [h2, ↓reduceIte]
      by_cases h3 : op = 3
      · simp only [h3, ↓reduceIte]
        split
        · rename_i hlt
          by_cases hsame : (⟨r0.toNat, hlt⟩ : Fin 4) = idx
          · rw [hsame, huse, hxfer]; simp [huse, hxfer]
          · split
            · split
              · exact ⟨huse, hxfer⟩
              · split
                · split
                  · split
                    · simp [setFinSlot_ne st.slots _ (Ne.symm hsame), huse, hxfer]
                    · exact ⟨huse, hxfer⟩
                  · exact ⟨huse, hxfer⟩
                · exact ⟨huse, hxfer⟩
            · exact ⟨huse, hxfer⟩
        · exact ⟨huse, hxfer⟩
      · simp only [h3, ↓reduceIte]
        by_cases h4 : op = 4
        · simp only [h4, ↓reduceIte]
          split
          · rename_i hlt
            by_cases hsame : (⟨r0.toNat, hlt⟩ : Fin 4) = idx
            · rw [hsame, huse, hxfer]; simp [huse, hxfer]
            · split
              · split
                · exact ⟨huse, hxfer⟩
                · split
                  · simp [setFinSlot_ne st.slots _ (Ne.symm hsame), huse, hxfer]
                  · exact ⟨huse, hxfer⟩
              · exact ⟨huse, hxfer⟩
          · exact ⟨huse, hxfer⟩
        · simp only [h4, ↓reduceIte]
          exact ⟨huse, hxfer⟩

/-- **Theorem 4.5 (`os_sip_no_split_brain_trace`)**:
For ANY finite trace of migration transitions `os_sip_migrate_trace`: once a live SIP
enters `TRANSFERRED (3)`, it remains `TRANSFERRED (3)` forever — it can NEVER return to
`RUNNING (1)` or `FROZEN (2)` (zero split-brain!), and any subsequent `CHECK_STEP_AND_CHARGE`
returns `ERR_SIP_TRANSFERRED (-17)`! -/
theorem os_sip_no_split_brain_trace
    (st : SipTableState) (idx : Fin 4)
    (huse : (st.slots idx).inUse = true)
    (hxfer : (st.slots idx).runState = SIP_STATE_TRANSFERRED)
    (targets : List (BitVec 64))
    (newWorld0 : BitVec 64) :
    let slotIdx := BitVec.ofNat 64 idx.val
    let stEnd := os_sip_migrate_trace st slotIdx targets
    (stEnd.slots idx).inUse = true ∧
    (stEnd.slots idx).runState = SIP_STATE_TRANSFERRED ∧
    (stEnd.slots idx).runState ≠ SIP_STATE_RUNNING ∧
    (stEnd.slots idx).runState ≠ SIP_STATE_FROZEN ∧
    (sipExecStep stEnd OP_SIP_CHECK_STEP slotIdx newWorld0 0#64 0#64 0#64 0#64 0#64 0#64).1 = ERR_SIP_TRANSFERRED := by
  have htrace : ∀ (ts : List (BitVec 64)) (s : SipTableState),
      (s.slots idx).inUse = true →
      (s.slots idx).runState = SIP_STATE_TRANSFERRED →
      let s' := os_sip_migrate_trace s (BitVec.ofNat 64 idx.val) ts
      (s'.slots idx).inUse = true ∧ (s'.slots idx).runState = SIP_STATE_TRANSFERRED := by
    intro ts
    induction ts with
    | nil =>
      intro s hu hx
      exact ⟨hu, hx⟩
    | cons t rest ih =>
      intro s hu hx
      have h1 := sipExecStep_preserves_transferred s idx hu hx OP_SIP_MIGRATE (BitVec.ofNat 64 idx.val) t 0#64 0#64 0#64 0#64 0#64 0#64
      exact ih _ h1.1 h1.2
  rcases htrace targets st huse hxfer with ⟨hendUse, hendXfer⟩
  have htoNat : (BitVec.ofNat 64 idx.val).toNat = idx.val := by
    have hi := idx.isLt
    simp [BitVec.toNat_ofNat]
    omega
  have hlt : idx.val < 4 := idx.isLt
  have hfin : (⟨idx.val, hlt⟩ : Fin 4) = idx := Fin.eta idx hlt
  refine ⟨hendUse, hendXfer, ?_, ?_, ?_⟩
  · rw [hendXfer]; decide
  · rw [hendXfer]; decide
  · dsimp only [sipExecStep]
    simp only [show (2 : Int) ≠ 1 by decide, htoNat, hlt, hfin, hendUse, hendXfer,
               beq_self_eq_true, ↓reduceDIte, ↓reduceIte]

/-- **Theorem 4.6 (`os_sip_no_split_brain_any_op_trace`)**:
Stronger universal trace theorem: even under an arbitrary interleaved sequence of ALL 4
SIP engine operations (`ADMIT_SPAWN`, `CHECK_STEP`, `HOTSWAP`, `MIGRATE`) across any slots,
a `TRANSFERRED` SIP can NEVER revert to `RUNNING` or `FROZEN`. -/
theorem os_sip_no_split_brain_any_op_trace
    (st : SipTableState) (idx : Fin 4)
    (huse : (st.slots idx).inUse = true)
    (hxfer : (st.slots idx).runState = SIP_STATE_TRANSFERRED)
    (cmds : List SipCmd) :
    let stEnd := os_sip_any_op_trace st cmds
    (stEnd.slots idx).inUse = true ∧
    (stEnd.slots idx).runState = SIP_STATE_TRANSFERRED ∧
    (stEnd.slots idx).runState ≠ SIP_STATE_RUNNING ∧
    (stEnd.slots idx).runState ≠ SIP_STATE_FROZEN := by
  have hloop : ∀ (cs : List SipCmd) (s : SipTableState),
      (s.slots idx).inUse = true →
      (s.slots idx).runState = SIP_STATE_TRANSFERRED →
      let s' := os_sip_any_op_trace s cs
      (s'.slots idx).inUse = true ∧ (s'.slots idx).runState = SIP_STATE_TRANSFERRED := by
    intro cs
    induction cs with
    | nil =>
      intro s hu hx
      exact ⟨hu, hx⟩
    | cons c rest ih =>
      intro s hu hx
      have h1 := sipExecStep_preserves_transferred s idx hu hx c.op c.r0 c.r1 c.r2 c.r3 c.r4 c.r5 c.r6 c.r7
      exact ih _ h1.1 h1.2
  rcases hloop cmds st huse hxfer with ⟨hu', hx'⟩
  refine ⟨hu', hx', ?_, ?_⟩
  · rw [hx']; decide
  · rw [hx']; decide

/-! ============================================================================
    SECTION 5: NMSH v1 Mesh 24-Byte Canonical Round-Trip & Hop-Bounded Delegation
    Matches `kernels/os/os_mesh_proto.nssa` byte-for-byte.
    ============================================================================ -/

/-- Exact NMSH v1 constants, opcodes & error codes matching `os_mesh_proto.nssa`. -/
abbrev MESH_MAGIC       : BitVec 32 := 0x48534D4E#32 -- "NMSH" LE
abbrev MESH_VERSION     : BitVec 8  := 1#8
abbrev MESH_HDR_BYTES   : Nat := 24
abbrev MESH_MAX_HOPS    : Nat := 8
abbrev MESH_CAP_ALL     : Nat := 0x1F
abbrev MESH_MAX_PAYLOAD : Nat := 1024

abbrev MESH_CAP_READ     : BitVec 64 := 0x01#64
abbrev MESH_CAP_WRITE    : BitVec 64 := 0x02#64
abbrev MESH_CAP_EXEC     : BitVec 64 := 0x08#64
abbrev MESH_CAP_DELEGATE : BitVec 64 := 0x10#64 -- bit 4 (= 16) in os_mesh_proto.nssa

abbrev OP_MESH_ENCODE_HEADER   : Int := 1
abbrev OP_MESH_DECODE_AND_AUTH : Int := 2
abbrev OP_MESH_DELEGATE_CAP    : Int := 3

abbrev MESH_ENCODE_OK              : Int := 24
abbrev ERR_MESH_CAP_DENIED         : Int := -30
abbrev ERR_MESH_BAD_HEADER         : Int := -31
abbrev ERR_DELEGATION_HOPS         : Int := -32
abbrev ERR_MESH_HOP_LIMIT          : Int := -33
abbrev ERR_MESH_BAD_CAPS           : Int := -34
abbrev ERR_MESH_UNKNOWN_OP         : Int := -35
abbrev ERR_MESH_PAYLOAD_TOO_LARGE  : Int := -39
abbrev ERR_MESH_BAD_ARGS           : Int := -44

/-- Canonical 24-byte LE NMSH v1 header fields. -/
structure MeshHeader where
  opcode     : BitVec 8
  capMask    : BitVec 16
  hopCount   : BitVec 16
  seq        : BitVec 32
  payloadLen : BitVec 32
  srcNodeId  : BitVec 32
  deriving DecidableEq, Repr

/-- Valid request (`1..=7`) or reply (`0x81..=0x87`) opcode check matching `os_mesh_proto.nssa`. -/
def meshValidOpcode (opc : BitVec 8) : Bool :=
  (decide (1 ≤ opc.toNat) && decide (opc.toNat ≤ 7)) ||
  (decide (0x81 ≤ opc.toNat) && decide (opc.toNat ≤ 0x87))

/-- Well-formedness predicate for a canonical NMSH v1 header. -/
def meshHeaderWellFormed (h : MeshHeader) : Prop :=
  meshValidOpcode h.opcode = true ∧
  h.capMask.toNat ≤ MESH_CAP_ALL ∧
  h.hopCount.toNat ≤ MESH_MAX_HOPS ∧
  h.payloadLen.toNat ≤ MESH_MAX_PAYLOAD

/-- Little-endian `u16` byte encoding & decoding. -/
def u16LeByte0 (v : BitVec 16) : UInt8 := UInt8.ofBitVec (BitVec.extractLsb' 0 8 v)
def u16LeByte1 (v : BitVec 16) : UInt8 := UInt8.ofBitVec (BitVec.extractLsb' 8 8 v)

def leBytesToU16 (b0 b1 : UInt8) : BitVec 16 :=
  BitVec.setWidth 16 b0.toBitVec ||| (BitVec.setWidth 16 b1.toBitVec <<< 8)

/-- Little-endian `u32` byte encoding & decoding. -/
def u32LeByte0 (v : BitVec 32) : UInt8 := UInt8.ofBitVec (BitVec.extractLsb' 0 8 v)
def u32LeByte1 (v : BitVec 32) : UInt8 := UInt8.ofBitVec (BitVec.extractLsb' 8 8 v)
def u32LeByte2 (v : BitVec 32) : UInt8 := UInt8.ofBitVec (BitVec.extractLsb' 16 8 v)
def u32LeByte3 (v : BitVec 32) : UInt8 := UInt8.ofBitVec (BitVec.extractLsb' 24 8 v)

def leBytesToU32 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  BitVec.setWidth 32 b0.toBitVec |||
  (BitVec.setWidth 32 b1.toBitVec <<< 8) |||
  (BitVec.setWidth 32 b2.toBitVec <<< 16) |||
  (BitVec.setWidth 32 b3.toBitVec <<< 24)

private theorem leBytesToU16_roundtrip (v : BitVec 16) :
    leBytesToU16 (u16LeByte0 v) (u16LeByte1 v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [leBytesToU16, u16LeByte0, u16LeByte1, UInt8.toBitVec_ofBitVec,
             BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8]
  · have hsub8 : i - 8 < 8 := by omega
    have hsub16 : i - 8 < 16 := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [h8, hsub8, hsub16, hadd]

private theorem leBytesToU32_roundtrip (v : BitVec 32) :
    leBytesToU32 (u32LeByte0 v) (u32LeByte1 v) (u32LeByte2 v) (u32LeByte3 v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [leBytesToU32, u32LeByte0, u32LeByte1, u32LeByte2, u32LeByte3,
             UInt8.toBitVec_ofBitVec, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · have h16 : i < 16 := by omega
    have h24 : i < 24 := by omega
    simp [h8, h16, h24]
  · by_cases h16 : i < 16
    · have h24 : i < 24 := by omega
      have h1s : i - 8 < 8 := by omega
      have h1s32 : i - 8 < 32 := by omega
      have h1a : 8 + (i - 8) = i := by omega
      simp [h8, h16, h24, h1s, h1s32, h1a]
    · by_cases h24 : i < 24
      · have h1s : ¬ (i - 8 < 8) := by omega
        have h2s : i - 16 < 8 := by omega
        have h2s32 : i - 16 < 32 := by omega
        have h2a : 16 + (i - 16) = i := by omega
        simp [h8, h16, h24, h1s, h2s, h2s32, h2a]
      · have h1s : ¬ (i - 8 < 8) := by omega
        have h2s : ¬ (i - 16 < 8) := by omega
        have h3s : i - 24 < 8 := by omega
        have h3s32 : i - 24 < 32 := by omega
        have h3a : 24 + (i - 24) = i := by omega
        simp [h8, h16, h24, h1s, h2s, h3s, h3s32, h3a]

/-- Canonical 24-byte LE NMSH v1 header encoder matching `os_mesh_proto.nssa` lines 105-113. -/
def encodeMeshHeader (h : MeshHeader) : List UInt8 :=
  [ u32LeByte0 MESH_MAGIC, u32LeByte1 MESH_MAGIC, u32LeByte2 MESH_MAGIC, u32LeByte3 MESH_MAGIC,
    UInt8.ofBitVec MESH_VERSION,
    UInt8.ofBitVec h.opcode,
    u16LeByte0 h.capMask, u16LeByte1 h.capMask,
    u16LeByte0 h.hopCount, u16LeByte1 h.hopCount,
    0, 0,
    u32LeByte0 h.seq, u32LeByte1 h.seq, u32LeByte2 h.seq, u32LeByte3 h.seq,
    u32LeByte0 h.payloadLen, u32LeByte1 h.payloadLen, u32LeByte2 h.payloadLen, u32LeByte3 h.payloadLen,
    u32LeByte0 h.srcNodeId, u32LeByte1 h.srcNodeId, u32LeByte2 h.srcNodeId, u32LeByte3 h.srcNodeId ]

/-- Canonical 24-byte LE NMSH v1 header decoder matching `os_mesh_proto.nssa` lines 135-167. -/
def decodeMeshHeader : List UInt8 → Option MeshHeader
  | [m0, m1, m2, m3, ver, opc, c0, c1, h0, h1, r0, r1,
     s0, s1, s2, s3, p0, p1, p2, p3, n0, n1, n2, n3] =>
    let magic := leBytesToU32 m0 m1 m2 m3
    let capMask := leBytesToU16 c0 c1
    let hopCount := leBytesToU16 h0 h1
    let reserved := leBytesToU16 r0 r1
    let seq := leBytesToU32 s0 s1 s2 s3
    let payloadLen := leBytesToU32 p0 p1 p2 p3
    let srcNodeId := leBytesToU32 n0 n1 n2 n3
    if (magic == MESH_MAGIC) &&
       (ver.toBitVec == MESH_VERSION) &&
       (reserved == 0#16) &&
       meshValidOpcode opc.toBitVec &&
       decide (capMask.toNat ≤ MESH_CAP_ALL) &&
       decide (hopCount.toNat ≤ MESH_MAX_HOPS) &&
       decide (payloadLen.toNat ≤ MESH_MAX_PAYLOAD) then
      some {
        opcode := opc.toBitVec
        capMask := capMask
        hopCount := hopCount
        seq := seq
        payloadLen := payloadLen
        srcNodeId := srcNodeId
      }
    else
      none
  | _ => none

/-- Required capability bitmask for each NMSH v1 request opcode (`os_mesh_proto.nssa` lines 170-190). -/
def meshRequiredCap (opc : BitVec 8) : BitVec 16 :=
  if (opc == 2#8) || (opc == 4#8) then 0x01#16       -- KV_GET / FS_READ -> READ
  else if (opc == 3#8) || (opc == 5#8) then 0x02#16  -- KV_SET / FS_WRITE -> WRITE
  else if opc == 6#8 then 0x10#16                    -- DELEGATE -> DELEGATE
  else if opc == 7#8 then 0x0A#16                    -- MIGRATE -> EXEC | WRITE
  else 0#16                                          -- PING / replies -> none

/-- Exact executable `DECODE_AND_AUTH` specification (`os_mesh_proto.nssa` lines 133-207). -/
def meshDecodeAndAuth (bytes : List UInt8) (pktLen : Nat) : Int × Option MeshHeader :=
  if pktLen < MESH_HDR_BYTES then
    (ERR_MESH_BAD_HEADER, none)
  else
    match decodeMeshHeader (bytes.take MESH_HDR_BYTES) with
    | none => (ERR_MESH_BAD_HEADER, none)
    | some hdr =>
      if MESH_HDR_BYTES + hdr.payloadLen.toNat ≤ pktLen then
        let need := meshRequiredCap hdr.opcode
        if (hdr.capMask &&& need) == need then
          (OS_OK, some hdr)
        else
          (ERR_MESH_CAP_DENIED, none)
      else
        (ERR_MESH_BAD_HEADER, none)

/-- Exact executable `DELEGATE_CAP` specification (`os_mesh_proto.nssa` lines 210-237):
returns `(rc, childCaps, nextHops)`. -/
def meshDelegateCap (parentCaps requestedCaps curHops : BitVec 64) :
    Int × BitVec 64 × BitVec 64 :=
  if decide (parentCaps.toNat ≤ MESH_CAP_ALL) && decide (requestedCaps.toNat ≤ MESH_CAP_ALL) then
    if (parentCaps &&& MESH_CAP_DELEGATE) != 0#64 then
      if curHops.toNat < MESH_MAX_HOPS then
        (OS_OK, parentCaps &&& requestedCaps, curHops + 1#64)
      else
        (ERR_DELEGATION_HOPS, 0#64, 0#64)
    else
      (ERR_MESH_CAP_DENIED, 0#64, 0#64)
  else
    (ERR_MESH_BAD_CAPS, 0#64, 0#64)

/-- **Theorem 5.1 (`os_mesh_hdr_encode_len`)**:
Every encoded NMSH v1 header is exact length 24 bytes. -/
theorem os_mesh_hdr_encode_len (h : MeshHeader) :
    (encodeMeshHeader h).length = MESH_HDR_BYTES := rfl

/-- **Theorem 5.2 (`os_mesh_hdr_roundtrip`)**:
For ALL well-formed 24-byte LE `NMSH v1` headers `h`,
`decodeMeshHeader (encodeMeshHeader h) = some h` (canonical round-trip!). -/
theorem os_mesh_hdr_roundtrip (h : MeshHeader) (hwf : meshHeaderWellFormed h) :
    decodeMeshHeader (encodeMeshHeader h) = some h := by
  rcases hwf with ⟨hopc, hcap, hhop, hpl⟩
  unfold encodeMeshHeader decodeMeshHeader
  have hmag : leBytesToU32 (u32LeByte0 MESH_MAGIC) (u32LeByte1 MESH_MAGIC)
      (u32LeByte2 MESH_MAGIC) (u32LeByte3 MESH_MAGIC) = MESH_MAGIC := leBytesToU32_roundtrip MESH_MAGIC
  have hcapEq : leBytesToU16 (u16LeByte0 h.capMask) (u16LeByte1 h.capMask) = h.capMask :=
    leBytesToU16_roundtrip h.capMask
  have hhopEq : leBytesToU16 (u16LeByte0 h.hopCount) (u16LeByte1 h.hopCount) = h.hopCount :=
    leBytesToU16_roundtrip h.hopCount
  have hrsv : leBytesToU16 0 0 = 0#16 := by decide
  have hseqEq : leBytesToU32 (u32LeByte0 h.seq) (u32LeByte1 h.seq)
      (u32LeByte2 h.seq) (u32LeByte3 h.seq) = h.seq := leBytesToU32_roundtrip h.seq
  have hplEq : leBytesToU32 (u32LeByte0 h.payloadLen) (u32LeByte1 h.payloadLen)
      (u32LeByte2 h.payloadLen) (u32LeByte3 h.payloadLen) = h.payloadLen := leBytesToU32_roundtrip h.payloadLen
  have hsrcEq : leBytesToU32 (u32LeByte0 h.srcNodeId) (u32LeByte1 h.srcNodeId)
      (u32LeByte2 h.srcNodeId) (u32LeByte3 h.srcNodeId) = h.srcNodeId := leBytesToU32_roundtrip h.srcNodeId
  simp only [hmag, hcapEq, hhopEq, hrsv, hseqEq, hplEq, hsrcEq,
             hopc, hcap, hhop, hpl,
             beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]

/-- **Theorem 5.3 (`os_mesh_delegate_attenuated_and_bounded`)**:
`DELEGATE_CAP` strictly enforces:
1. On success (`rc = 0`):
   - `child_caps ⊆ parent_caps` AND `(child_caps &&& ~~~parent_caps) = 0#64`
   - `child_caps ⊆ requested_caps` AND `(child_caps &&& ~~~requested_caps) = 0#64`
   - `child_caps ≤ 0x1F`
   - `next_hops = cur_hops + 1#64` AND `next_hops.toNat = cur_hops.toNat + 1 ≤ 8`
   - parent carried `MESH_CAP_DELEGATE (0x10)`.
2. Missing `MESH_CAP_DELEGATE` fails closed with `ERR_MESH_CAP_DENIED (-30)`.
3. `cur_hops ≥ 8` fails closed with `ERR_DELEGATION_HOPS (-32)`. -/
theorem os_mesh_delegate_attenuated_and_bounded
    (parentCaps requestedCaps curHops : BitVec 64) :
    let res := meshDelegateCap parentCaps requestedCaps curHops
    (res.1 = OS_OK →
      (res.2.1 &&& parentCaps) = res.2.1 ∧
      (res.2.1 &&& ~~~parentCaps) = 0#64 ∧
      (res.2.1 &&& requestedCaps) = res.2.1 ∧
      (res.2.1 &&& ~~~requestedCaps) = 0#64 ∧
      res.2.1.toNat ≤ MESH_CAP_ALL ∧
      res.2.2 = curHops + 1#64 ∧
      res.2.2.toNat = curHops.toNat + 1 ∧
      res.2.2.toNat ≤ MESH_MAX_HOPS ∧
      (parentCaps &&& MESH_CAP_DELEGATE) ≠ 0#64) ∧
    (parentCaps.toNat ≤ MESH_CAP_ALL →
      requestedCaps.toNat ≤ MESH_CAP_ALL →
      (parentCaps &&& MESH_CAP_DELEGATE) = 0#64 →
      res.1 = ERR_MESH_CAP_DENIED) ∧
    (parentCaps.toNat ≤ MESH_CAP_ALL →
      requestedCaps.toNat ≤ MESH_CAP_ALL →
      (parentCaps &&& MESH_CAP_DELEGATE) ≠ 0#64 →
      MESH_MAX_HOPS ≤ curHops.toNat →
      res.1 = ERR_DELEGATION_HOPS) := by
  dsimp only [meshDelegateCap]
  refine ⟨?_, ?_, ?_⟩
  · intro hok
    by_cases hcaps : decide (parentCaps.toNat ≤ MESH_CAP_ALL) && decide (requestedCaps.toNat ≤ MESH_CAP_ALL)
    · simp only [hcaps, ↓reduceIte] at hok ⊢
      by_cases hdel : (parentCaps &&& MESH_CAP_DELEGATE) != 0#64
      · simp only [hdel, ↓reduceIte] at hok ⊢
        by_cases hhops : curHops.toNat < MESH_MAX_HOPS
        · simp only [hhops, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcaps
          have hdelNe : (parentCaps &&& MESH_CAP_DELEGATE) ≠ 0#64 := bne_iff_ne.mp hdel
          have hhops8 : curHops.toNat < 8 := hhops
          have hadd : (curHops + 1#64).toNat = curHops.toNat + 1 := by
            rw [BitVec.toNat_add]
            have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
            rw [h1]
            exact Nat.mod_eq_of_lt (by omega)
          have hchildLe : (parentCaps &&& requestedCaps).toNat ≤ MESH_CAP_ALL :=
            Nat.le_trans (bv64_and_le_left parentCaps requestedCaps) hcaps.1
          have hleMax : (curHops + 1#64).toNat ≤ MESH_MAX_HOPS := by
            change (curHops + 1#64).toNat ≤ 8
            omega
          exact ⟨bv64_and_self_subset_left parentCaps requestedCaps,
                 bv64_and_not_self_zero parentCaps requestedCaps,
                 bv64_and_self_subset_right parentCaps requestedCaps,
                 bv64_and_not_right_zero parentCaps requestedCaps,
                 hchildLe, trivial, hadd, hleMax, hdelNe⟩
        · simp [hhops] at hok
      · simp [hdel] at hok
    · simp [hcaps] at hok
  · intro hp hr hnodel
    simp [hp, hr, hnodel]
  · intro hp hr hhasdel hge
    have hdelTrue : ((parentCaps &&& MESH_CAP_DELEGATE) != 0#64) = true := bne_iff_ne.mpr hhasdel
    have hltFalse : ¬ (curHops.toNat < MESH_MAX_HOPS) := by omega
    simp [hp, hr, hdelTrue, hltFalse]

/-- **Theorem 5.4 (`os_mesh_decode_truncated_fails_closed`)**:
Any packet shorter than 24 bytes fails closed with `ERR_MESH_BAD_HEADER (-31)`. -/
theorem os_mesh_decode_truncated_fails_closed (bytes : List UInt8) (pktLen : Nat)
    (hshort : pktLen < MESH_HDR_BYTES) :
    meshDecodeAndAuth bytes pktLen = (ERR_MESH_BAD_HEADER, none) := by
  simp [meshDecodeAndAuth, hshort]

/-! ============================================================================
    SECTION 6: End-to-End Machine-Code Bridge Theorems
    Connects `X86_64StoreWorldSem.validateStoreWorldLinked_sound` &
    `validateStoreWorldLinked_inclusive_sound` directly to hardware `post.mem`!
    ============================================================================ -/

/-- **Theorem 6.1 (`store_world_pcc_preserves_os_invariant`)**:
End-to-End Machine-Code Bridge Theorem!
Given ANY high-level OS security invariant `Inv : Mem → Prop`, ANY `StoreWorldProg`,
validated linked x86-64 machine bytes (`validateStoreWorldLinked ... = true`), and a proof
that `evalStoreWorldProg` preserves `Inv`, then **EVERY execution of the linked x86-64
machine bytes (`ExecStoreWorldLinked`) under arbitrary adversarial `havoc` and arbitrary
initial stack memory `stackMem0`** halts within `swStepBound`, preserves `Inv` on the
concrete post-state hardware memory `post.mem`, and satisfies full System V AMD64 ABI +
frame + static stack bounds! -/
theorem store_world_pcc_preserves_os_invariant
    (Inv : Mem → Prop)
    (prog : StoreWorldProg)
    (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateStoreWorldLinked prog callees callerChunks linkedImageChunks = true)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound prog (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hsafe : SWProgSafe prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable)
    (hinv0 : Inv init.mem0)
    (hpres : Inv init.mem0 →
        Inv (evalStoreWorldProg prog (callees.map LinkedCallee.toLinkEntry)
              init.rdi init.rsi init.rdx init.rcx init.mem0).2) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let spec := evalStoreWorldProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked linkedImageChunks.flatten callees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound prog linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      post.mem = spec.2 ∧
      Inv post.mem ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ swStaticStackBound prog linkTable := by
  dsimp only
  intro havoc
  have hsound := validateStoreWorldLinked_sound prog callees callerChunks linkedImageChunks
    hval hframes init writable stackLimit stackMem0 halign hstack hdisj hsafe havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0).2 := funext hmemPt
  have hinvPost : Inv post.mem := by
    rw [hmemEq]
    exact hpres hinv0
  exact ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemEq, hinvPost, hframe,
         hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩

/-- **Theorem 6.2 (`store_world_pcc_refines_abstract_os_step`)**:
Abstract-State Refinement Bridge Theorem!
Connects ANY abstract OS state machine `(α, Rep, AbsInv, absStep)` (such as the 5
Pure Noble OS engines proved in Sections 1–5) directly to concrete linked x86-64 machine
code execution (`ExecStoreWorldLinked`):
if `absStep` preserves `AbsInv` and `evalStoreWorldProg` refines `absStep` under memory
representation `Rep : α → Mem → Prop`, then EVERY hardware execution of the PCC-verified
linked x86-64 bytes returns the exact abstract return code `(absStep ...).1`, establishes
`Rep st' post.mem`, AND preserves `AbsInv st'` on the post-state hardware memory! -/
theorem store_world_pcc_refines_abstract_os_step
    {α : Type}
    (Rep : α → Mem → Prop)
    (AbsInv : α → Prop)
    (absStep : α → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 × α)
    (prog : StoreWorldProg)
    (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateStoreWorldLinked prog callees callerChunks linkedImageChunks = true)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound prog (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hsafe : SWProgSafe prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable)
    (st0 : α)
    (hinv0 : AbsInv st0)
    (habsPres : ∀ st a0 a1 a2 a3, AbsInv st → AbsInv (absStep st a0 a1 a2 a3).2)
    (hsim :
      let linkTable := callees.map LinkedCallee.toLinkEntry
      let spec := evalStoreWorldProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
      let absRes := absStep st0 init.rdi init.rsi init.rdx init.rcx
      spec.1 = absRes.1 ∧ Rep absRes.2 spec.2) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let absRes := absStep st0 init.rdi init.rsi init.rdx init.rcx
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked linkedImageChunks.flatten callees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound prog linkTable init ∧
      post.halted = true ∧
      post.rax = absRes.1 ∧
      Rep absRes.2 post.mem ∧
      AbsInv absRes.2 ∧
      memFramePreserved init.mem0 post.mem writable := by
  dsimp only
  intro havoc
  have hsound := validateStoreWorldLinked_sound prog callees callerChunks linkedImageChunks
    hval hframes init writable stackLimit stackMem0 halign hstack hdisj hsafe havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe, _⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0).2 := funext hmemPt
  have hraxEq : post.rax = (absStep st0 init.rdi init.rsi init.rdx init.rcx).1 := by
    rw [hrax, hsim.1]
  have hrepPost : Rep (absStep st0 init.rdi init.rsi init.rdx init.rcx).2 post.mem := by
    rw [hmemEq]
    exact hsim.2
  have hinvPost : AbsInv (absStep st0 init.rdi init.rsi init.rdx init.rcx).2 :=
    habsPres st0 init.rdi init.rsi init.rdx init.rcx hinv0
  exact ⟨steps, post, hexec, hsteps, hhalt, hraxEq, hrepPost, hinvPost, hframe⟩

/-- **Theorem 6.3 (`store_world_pcc_inclusive_preserves_os_invariant`)**:
Inclusive Resource-Bounded End-to-End Machine-Code Bridge Theorem!
Lifts `Inv` preservation through `validateStoreWorldLinked_inclusive_sound`, simultaneously
certifying `ExecStoreWorldLinkedWithRes`, inclusive modeled step budget
`totalSteps ≤ swInclusiveStepBound`, callee resource soundness, AND `Inv post.mem`! -/
theorem store_world_pcc_inclusive_preserves_os_invariant
    (Inv : Mem → Prop)
    (prog : StoreWorldProg)
    (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateStoreWorldLinked prog callees callerChunks linkedImageChunks = true)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : swStaticStackBound prog (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hsafe : SWProgSafe prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable)
    (hinv0 : Inv init.mem0)
    (hpres : Inv init.mem0 →
        Inv (evalStoreWorldProg prog (callees.map LinkedCallee.toLinkEntry)
              init.rdi init.rsi init.rdx init.rcx init.mem0).2) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let spec := evalStoreWorldProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecStoreWorldLinkedWithRes linkedImageChunks.flatten callees havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound prog linkTable init ∧
      totalSteps ≤ swInclusiveStepBound prog linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      post.mem = spec.2 ∧
      Inv post.mem ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.maxStackUsed ≤ swStaticStackBound prog linkTable := by
  dsimp only
  intro havoc
  have hsound := validateStoreWorldLinked_inclusive_sound prog callees callerChunks linkedImageChunks
    hval hframes hres init writable stackLimit stackMem0 halign hstack hdisj hsafe havoc
  rcases hsound with ⟨steps, totalSteps, post, hexec, hsteps, htot, hhalt, hrax, hmemPt, hframe,
                      _, _, _, _, _, _, _, _, hstk⟩
  have hmemEq : post.mem =
      (evalStoreWorldProg prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0).2 := funext hmemPt
  have hinvPost : Inv post.mem := by
    rw [hmemEq]
    exact hpres hinv0
  exact ⟨steps, totalSteps, post, hexec, hsteps, htot, hhalt, hrax, hmemEq, hinvPost, hframe, hstk⟩

/-- Multi-step sequential composition of StoreWorld memory evaluations over a trace of
4-argument OS kernel invocations `(rdi, rsi, rdx, rcx)`. -/
def evalStoreWorldTrace (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (mem0 : Mem) (calls : List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)) : Mem :=
  calls.foldl (fun m args => (evalStoreWorldProg prog linkTable args.1 args.2.1 args.2.2.1 args.2.2.2 m).2) mem0

/-- **Theorem 6.4 (`store_world_pcc_preserves_os_invariant_trace`)**:
Multi-step inductive invariant preservation: if every single StoreWorld OS call preserves
`Inv : Mem → Prop`, then ANY finite sequence of OS kernel invocations preserves `Inv` from
`mem0` through the entire execution trace. -/
theorem store_world_pcc_preserves_os_invariant_trace
    (Inv : Mem → Prop)
    (prog : StoreWorldProg) (linkTable : List LinkEntry)
    (hstep : ∀ (a0 a1 a2 a3 : BitVec 64) (m : Mem),
      Inv m → Inv (evalStoreWorldProg prog linkTable a0 a1 a2 a3 m).2)
    (calls : List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64))
    (mem0 : Mem) (hinv0 : Inv mem0) :
    Inv (evalStoreWorldTrace prog linkTable mem0 calls) := by
  induction calls generalizing mem0 with
  | nil => exact hinv0
  | cons args rest ih =>
    exact ih (evalStoreWorldProg prog linkTable args.1 args.2.1 args.2.2.1 args.2.2.2 mem0).2
      (hstep args.1 args.2.1 args.2.2.1 args.2.2.2 mem0 hinv0)

end NobleOsInvariantsSem

/-! ============================================================================
    AXIOM AUDIT FOR EVERY EXPORTED THEOREM
    Must be strictly a subset of `["propext", "Classical.choice", "Quot.sound"]`.
    ============================================================================ -/
#print axioms NobleOsInvariantsSem.os_cap_attenuate_monotone
#print axioms NobleOsInvariantsSem.os_cap_attenuate_step_no_escalation
#print axioms NobleOsInvariantsSem.os_cap_revoke_invalidates_stale
#print axioms NobleOsInvariantsSem.os_cap_check_read_only
#print axioms NobleOsInvariantsSem.os_linear_ring_slot_states_disjoint
#print axioms NobleOsInvariantsSem.os_linear_ring_init_inv
#print axioms NobleOsInvariantsSem.os_linear_ring_step_preserves_invariant
#print axioms NobleOsInvariantsSem.os_linear_ring_no_double_consume
#print axioms NobleOsInvariantsSem.os_linear_ring_fail_no_mutation
#print axioms NobleOsInvariantsSem.os_cafs_folded_cksum_const_exact
#print axioms NobleOsInvariantsSem.os_cafs_alloc_within_bounds
#print axioms NobleOsInvariantsSem.os_cafs_tamper_fails_closed
#print axioms NobleOsInvariantsSem.os_cafs_corrupt_sb_fails_closed
#print axioms NobleOsInvariantsSem.os_sip_hotswap_subsumption_refl
#print axioms NobleOsInvariantsSem.os_sip_hotswap_subsumption_trans
#print axioms NobleOsInvariantsSem.os_sip_hotswap_escalation_rejected
#print axioms NobleOsInvariantsSem.os_sip_hotswap_preserves_world
#print axioms NobleOsInvariantsSem.os_sip_no_split_brain_trace
#print axioms NobleOsInvariantsSem.os_sip_no_split_brain_any_op_trace
#print axioms NobleOsInvariantsSem.os_mesh_hdr_encode_len
#print axioms NobleOsInvariantsSem.os_mesh_hdr_roundtrip
#print axioms NobleOsInvariantsSem.os_mesh_delegate_attenuated_and_bounded
#print axioms NobleOsInvariantsSem.os_mesh_decode_truncated_fails_closed
#print axioms NobleOsInvariantsSem.store_world_pcc_preserves_os_invariant
#print axioms NobleOsInvariantsSem.store_world_pcc_refines_abstract_os_step
#print axioms NobleOsInvariantsSem.store_world_pcc_inclusive_preserves_os_invariant
#print axioms NobleOsInvariantsSem.store_world_pcc_preserves_os_invariant_trace
