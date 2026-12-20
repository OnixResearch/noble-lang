/-!
# FleetQuorumAuthProof — Machine-Checked Lean 4 Proof for `aspen_quorum_auth.nssa`

Formalizes the Onix Fleet Hardware-Rooted Quorum & Lease Non-Escalation Kernel
(`kernels/fleet/aspen_quorum_auth.nssa`) over its exact 128-byte request attestation bundle
and 4 fixed verified-signature slots, and proves:
1. Strict TTL non-escalation (`1 ≤ approved ≤ requested ≤ max ≤ 86400`)
2. Non-expired window and strictly monotonic anti-replay nonce
3. Tier 0 (`CONTINUITY`) requires iPhone SE primary (`shard 0 -> bit 0`)
4. Tier 2 (`ROOT_CRITICAL`) requires `≥ 2` distinct verified hardware shards (2-of-4 quorum)
5. Duplicate `[shard 0, shard 0]` with `sig_count = 2` is ALWAYS rejected with `-10` (never `0`)

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`.

## Scope (audit L1/L2, 2026-12-20)

The `eval…` function below is a hand-written Lean model of the `.nssa` kernel. Nothing in
Lean connects it to the `.nssa` program, the StoreWorld semantics or either ISA's bytes; the
model/kernel correspondence is differential-test evidence only. The laws are input validation
over request fields the caller supplies (signature flags, shard IDs, clocks, nonces, digests,
channel counts); a security claim about what those fields measure needs a composition theorem
with whatever produces them.
-/

namespace FleetQuorumAuthProof

/-- A single 8-byte verified-signature slot in `%req[88..120)`:
- `shard_id ∈ {0=iPhone_SE, 1=MacPro_SE, 2=YubiKey_FIDO2, 3=Offline_Metal}`
- `sig_verified = 1` iff verified by the P-256 SE / ML-DSA-87 / Ed25519 kernel -/
structure SigSlot where
  shard_id : UInt32
  sig_verified : UInt32
  deriving DecidableEq, Repr

/-- Exact 128-byte request attestation bundle + length argument for `aspen_quorum_auth`. -/
structure QuorumInput where
  req_len : Int
  action_tier : UInt64
  now : UInt64
  expires_at : UInt64
  requested_ttl : UInt64
  approved_ttl : UInt64
  max_ttl : UInt64
  nonce_seq : UInt64
  last_seen_nonce : UInt64
  expected_host : UInt64
  signed_host : UInt64
  sig_count : UInt64
  slot0 : SigSlot
  slot1 : SigSlot
  slot2 : SigSlot
  slot3 : SigSlot
  reserved_zero : UInt64
  deriving DecidableEq, Repr

/-- Single iteration of Step 8 in `aspen_quorum_auth.nssa` (lines 173-204). -/
def evalSlotStep (state : Int × UInt64) (slot : SigSlot) : Int × UInt64 :=
  let (decision, mask) := state
  if decision = 0 then
    if slot.sig_verified = 1 then
      if slot.shard_id ≤ 3 then
        let shardBit : UInt64 := (1 : UInt64) <<< slot.shard_id.toUInt64
        if (mask &&& shardBit) = 0 then
          (0, mask ||| shardBit)
        else
          (-10, mask)
      else
        (-9, mask)
    else
      (-8, mask)
  else
    (decision, mask)

/-- Bounded loop `for %i in 0..%sig_count` over the 4 fixed signature slots (Step 8). -/
def evalSigSlots (inp : QuorumInput) : Int × UInt64 :=
  let n := inp.sig_count.toNat
  let s0 := if 0 < n then evalSlotStep (0, 0) inp.slot0 else (0, 0)
  let s1 := if 1 < n then evalSlotStep s0 inp.slot1 else s0
  let s2 := if 2 < n then evalSlotStep s1 inp.slot2 else s1
  let s3 := if 3 < n then evalSlotStep s2 inp.slot3 else s2
  s3

/-- Accumulated 4-bit distinct verified shard mask produced by Step 8. -/
def distinctShardMask (inp : QuorumInput) : UInt64 :=
  (evalSigSlots inp).2

/-- Exact 4-bit popcount of `distinctShardMask` matching lines 208-218 of
`aspen_quorum_auth.nssa`. -/
def popcount4 (mask : UInt64) : Nat :=
  (mask &&& 1).toNat +
  ((mask >>> 1) &&& 1).toNat +
  ((mask >>> 2) &&& 1).toNat +
  ((mask >>> 3) &&& 1).toNat

/-- True iff every trailing unused signature slot `[sig_count..4)` is all-zero
(matching Step 10 of `aspen_quorum_auth.nssa`). -/
def slotIsZero (s : SigSlot) : Prop :=
  s.shard_id = 0 ∧ s.sig_verified = 0

instance (s : SigSlot) : Decidable (slotIsZero s) := by
  unfold slotIsZero; infer_instance

def unusedSlotsZero (inp : QuorumInput) : Prop :=
  (inp.sig_count ≤ 0 → slotIsZero inp.slot0) ∧
  (inp.sig_count ≤ 1 → slotIsZero inp.slot1) ∧
  (inp.sig_count ≤ 2 → slotIsZero inp.slot2) ∧
  (inp.sig_count ≤ 3 → slotIsZero inp.slot3)

instance (inp : QuorumInput) : Decidable (unusedSlotsZero inp) := by
  unfold unusedSlotsZero; infer_instance

/-- Hand-written model of `kernels/fleet/aspen_quorum_auth.nssa` (not linked to its bytes). -/
def evalQuorumAuth (inp : QuorumInput) : Int :=
  if inp.req_len = 128 then
    if inp.action_tier ≤ 2 then
      if inp.now < inp.expires_at ∧ inp.expires_at - inp.now ≤ inp.max_ttl then
        if 1 ≤ inp.approved_ttl ∧ inp.approved_ttl ≤ inp.requested_ttl ∧
           inp.approved_ttl ≤ inp.expires_at - inp.now ∧
           inp.requested_ttl ≤ inp.max_ttl ∧ inp.max_ttl ≤ 86400 then
          if inp.last_seen_nonce < inp.nonce_seq then
            if inp.signed_host = inp.expected_host ∧ inp.expected_host ≠ 0 then
              if 1 ≤ inp.sig_count ∧ inp.sig_count ≤ 4 then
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
                  else
                    tierDec
                else
                  slotRes.1
              else -7
            else -6
          else -5
        else -4
      else -3
    else -2
  else -1

/-- Header validity predicate summarizing Steps 1..6 (everything prior to signature slots). -/
def HeaderValid (inp : QuorumInput) : Prop :=
  inp.req_len = 128 ∧
  inp.action_tier ≤ 2 ∧
  inp.now < inp.expires_at ∧
  inp.expires_at - inp.now ≤ inp.max_ttl ∧
  1 ≤ inp.approved_ttl ∧
  inp.approved_ttl ≤ inp.requested_ttl ∧
  inp.approved_ttl ≤ inp.expires_at - inp.now ∧
  inp.requested_ttl ≤ inp.max_ttl ∧
  inp.max_ttl ≤ 86400 ∧
  inp.last_seen_nonce < inp.nonce_seq ∧
  inp.signed_host = inp.expected_host ∧
  inp.expected_host ≠ 0

private theorem ite_pos {p : Prop} [d : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases d with
  | isTrue _ => rfl
  | isFalse hnp => exact absurd hp hnp

private theorem ite_neg {p : Prop} [d : Decidable p] {a b : α} (hnp : ¬ p) :
    (if p then a else b) = b := by
  cases d with
  | isTrue hp => exact absurd hp hnp
  | isFalse _ => rfl

private theorem ite_eq_zero_of_ne {p : Prop} [d : Decidable p] {a k : Int}
    (hk : k ≠ 0) (h : (if p then a else k) = 0) : p ∧ a = 0 := by
  cases d with
  | isTrue hp => exact ⟨hp, h⟩
  | isFalse _ => exact absurd h hk

/-- Theorem 1 (No TTL Escalation): Any admitted attestation satisfies
`1 ≤ approved_ttl ≤ requested_ttl ≤ max_ttl ≤ 86400` AND `approved_ttl ≤ expires_at - now`. -/
theorem quorum_admitted_no_ttl_escalation (inp : QuorumInput)
    (h : evalQuorumAuth inp = 0) :
    1 ≤ inp.approved_ttl ∧ inp.approved_ttl ≤ inp.requested_ttl ∧
    inp.approved_ttl ≤ inp.expires_at - inp.now ∧
    inp.requested_ttl ≤ inp.max_ttl ∧ inp.max_ttl ≤ 86400 := by
  unfold evalQuorumAuth at h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨hTtl, _⟩ := ite_eq_zero_of_ne (by decide) h
  exact hTtl

/-- Theorem 2 (Non-Expired & Fresh Monotonic Nonce): Any admitted attestation is
unexpired within `max_ttl` and strictly advances `nonce_seq > last_seen_nonce`. -/
theorem quorum_admitted_not_expired_and_fresh_nonce (inp : QuorumInput)
    (h : evalQuorumAuth inp = 0) :
    inp.now < inp.expires_at ∧ inp.expires_at - inp.now ≤ inp.max_ttl ∧
    inp.last_seen_nonce < inp.nonce_seq := by
  unfold evalQuorumAuth at h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨hExp, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨hNonce, _⟩ := ite_eq_zero_of_ne (by decide) h
  exact ⟨hExp.1, hExp.2, hNonce⟩

/-- Theorem 3 (Tier 0 Continuity Gate): Any admitted Tier 0 (`CONTINUITY`) request
contains a verified iPhone SE signature (`shard 0 -> bit 0` set in `distinctShardMask`). -/
theorem quorum_tier0_requires_iphone_se (inp : QuorumInput)
    (h : evalQuorumAuth inp = 0) (hTier : inp.action_tier = 0) :
    (distinctShardMask inp &&& 1) ≠ 0 := by
  unfold evalQuorumAuth at h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  dsimp only at h
  by_cases hSlot : (evalSigSlots inp).1 = 0
  · rw [ite_pos hSlot] at h
    rw [ite_pos hTier] at h
    by_cases hBit : ((evalSigSlots inp).2 &&& 1) ≠ 0
    · exact hBit
    · rw [ite_neg hBit] at h
      rw [ite_neg (by decide : ¬ ((-11 : Int) = 0))] at h
      exact absurd h (by decide)
  · rw [ite_neg hSlot] at h
    exact absurd h hSlot

/-- Theorem 4 (Tier 2 Root-Critical Quorum Gate): Any admitted Tier 2 (`ROOT_CRITICAL`)
request has at least 2 distinct verified hardware shards (`popcount4 ≥ 2`). -/
theorem quorum_tier2_requires_two_distinct_shards (inp : QuorumInput)
    (h : evalQuorumAuth inp = 0) (hTier : inp.action_tier = 2) :
    popcount4 (distinctShardMask inp) ≥ 2 := by
  unfold evalQuorumAuth at h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  dsimp only at h
  by_cases hSlot : (evalSigSlots inp).1 = 0
  · rw [ite_pos hSlot] at h
    have hNe0 : inp.action_tier ≠ 0 := by rw [hTier]; decide
    have hNe1 : inp.action_tier ≠ 1 := by rw [hTier]; decide
    rw [ite_neg hNe0, ite_neg hNe1] at h
    by_cases hPop : 2 ≤ popcount4 (evalSigSlots inp).2
    · exact hPop
    · rw [ite_neg hPop] at h
      rw [ite_neg (by decide : ¬ ((-13 : Int) = 0))] at h
      exact absurd h (by decide)
  · rw [ite_neg hSlot] at h
    exact absurd h hSlot

/-- Theorem 5a (Duplicate iPhone Shard Attack Rejected with `-10`):
Presenting two verified signatures from `[shard 0, shard 0]` (`sig_count = 2`) with a
valid request header ALWAYS returns `-10` (`E_DUPLICATE_SHARD`) and never `0`. -/
theorem quorum_duplicate_iphone_shard_rejected (inp : QuorumInput)
    (hHdr : HeaderValid inp)
    (hCount : inp.sig_count = 2)
    (hSlot0 : inp.slot0 = { shard_id := 0, sig_verified := 1 })
    (hSlot1 : inp.slot1 = { shard_id := 0, sig_verified := 1 }) :
    evalQuorumAuth inp = -10 ∧ evalQuorumAuth inp ≠ 0 := by
  rcases hHdr with ⟨hLen, hTier, hExp1, hExp2, hTtl1, hTtl2, hTtlRem, hTtl3, hTtl4, hNonce, hHost1, hHost2⟩
  have hSlots : evalSigSlots inp = (-10, 1) := by
    unfold evalSigSlots
    rw [hCount, hSlot0, hSlot1]
    rfl
  have hCountBounds : 1 ≤ inp.sig_count ∧ inp.sig_count ≤ 4 := by
    rw [hCount]; decide
  have hEval : evalQuorumAuth inp = -10 := by
    unfold evalQuorumAuth
    rw [ite_pos hLen, ite_pos hTier, ite_pos ⟨hExp1, hExp2⟩,
        ite_pos ⟨hTtl1, hTtl2, hTtlRem, hTtl3, hTtl4⟩, ite_pos hNonce,
        ite_pos ⟨hHost1, hHost2⟩, ite_pos hCountBounds]
    dsimp only
    rw [hSlots]
    exact ite_neg (by decide : ¬ ((-10 : Int) = 0))
  exact ⟨hEval, by rw [hEval]; decide⟩

private theorem evalSlotStep_dup0 (v0 v1 : UInt32) :
    (evalSlotStep (evalSlotStep (0, 0) { shard_id := 0, sig_verified := v0 })
      { shard_id := 0, sig_verified := v1 }).1 ≠ 0 := by
  by_cases hv0 : v0 = 1
  · subst hv0
    by_cases hv1 : v1 = 1
    · subst hv1
      decide
    · unfold evalSlotStep
      dsimp only
      rw [ite_pos rfl, ite_pos rfl, ite_pos (by decide : (0 : UInt32) ≤ 3),
          ite_pos (by decide : ((0 : UInt64) &&& ((1 : UInt64) <<< (0 : UInt32).toUInt64)) = 0)]
      dsimp only
      rw [ite_pos rfl, ite_neg hv1]
      decide
  · unfold evalSlotStep
    dsimp only
    rw [ite_pos rfl, ite_neg hv0]
    dsimp only
    rw [ite_neg (by decide : ¬ ((-8 : Int) = 0))]
    decide

/-- Theorem 5b (Unconditional Duplicate iPhone Shard Denial):
Even without any header assumptions, duplicate `[shard 0, shard 0]` with `sig_count = 2`
can NEVER be admitted (`evalQuorumAuth inp ≠ 0`). -/
theorem quorum_duplicate_iphone_shard_never_admitted (inp : QuorumInput)
    (hCount : inp.sig_count = 2)
    (hSlot0 : inp.slot0.shard_id = 0)
    (hSlot1 : inp.slot1.shard_id = 0) :
    evalQuorumAuth inp ≠ 0 := by
  intro h
  unfold evalQuorumAuth at h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  dsimp only at h
  have hStep : (evalSigSlots inp).1 ≠ 0 := by
    unfold evalSigSlots
    rw [hCount]
    have h2 : (2 : UInt64).toNat = 2 := rfl
    rw [h2]
    dsimp only
    rw [ite_pos (by decide : 0 < 2), ite_pos (by decide : 1 < 2),
        ite_neg (by decide : ¬ (2 < 2)), ite_neg (by decide : ¬ (3 < 2))]
    rcases inp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨id0, v0⟩, ⟨id1, v1⟩, _, _, _⟩
    dsimp only at hSlot0 hSlot1 ⊢
    subst hSlot0 hSlot1
    exact evalSlotStep_dup0 v0 v1
  rw [ite_neg hStep] at h
  exact hStep h

/-- Bonus: Tier 1 (`LEASE_APPROVAL`) requires iPhone SE (bit 0) or YubiKey FIDO2 (bit 2). -/
theorem quorum_tier1_requires_iphone_or_yubikey (inp : QuorumInput)
    (h : evalQuorumAuth inp = 0) (hTier : inp.action_tier = 1) :
    (distinctShardMask inp &&& 0x5) ≠ 0 := by
  unfold evalQuorumAuth at h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  dsimp only at h
  by_cases hSlot : (evalSigSlots inp).1 = 0
  · rw [ite_pos hSlot] at h
    have hNe0 : inp.action_tier ≠ 0 := by rw [hTier]; decide
    rw [ite_neg hNe0, ite_pos hTier] at h
    by_cases hBit : ((evalSigSlots inp).2 &&& 5) ≠ 0
    · exact hBit
    · rw [ite_neg hBit] at h
      rw [ite_neg (by decide : ¬ ((-12 : Int) = 0))] at h
      exact absurd h (by decide)
  · rw [ite_neg hSlot] at h
    exact absurd h hSlot

/-- Non-vacuity witness: a valid Tier 2 2-of-4 quorum request (iPhone SE + YubiKey FIDO2)
is admitted (`= 0`). -/
theorem quorum_non_vacuous :
    ∃ inp : QuorumInput, evalQuorumAuth inp = 0 :=
  ⟨{ req_len := 128
     action_tier := 2
     now := 1000
     expires_at := 1600
     requested_ttl := 600
     approved_ttl := 600
     max_ttl := 3600
     nonce_seq := 42
     last_seen_nonce := 41
     expected_host := 0xCAFEBABE
     signed_host := 0xCAFEBABE
     sig_count := 2
     slot0 := { shard_id := 0, sig_verified := 1 }
     slot1 := { shard_id := 2, sig_verified := 1 }
     slot2 := { shard_id := 0, sig_verified := 0 }
     slot3 := { shard_id := 0, sig_verified := 0 }
     reserved_zero := 0 }, rfl⟩

#print axioms quorum_admitted_no_ttl_escalation
#print axioms quorum_admitted_not_expired_and_fresh_nonce
#print axioms quorum_tier0_requires_iphone_se
#print axioms quorum_tier2_requires_two_distinct_shards
#print axioms quorum_duplicate_iphone_shard_rejected
#print axioms quorum_duplicate_iphone_shard_never_admitted
#print axioms quorum_tier1_requires_iphone_or_yubikey
#print axioms quorum_non_vacuous

end FleetQuorumAuthProof
