/-!
# FleetMantleSealProof — Machine-Checked Lean 4 Proof for `mantle_seal_verify.nssa`

Formalizes the Mantle Generation Seal, `/dev/null` Mask Rule & Double-Build Store
Admission Kernel (`kernels/fleet/mantle_seal_verify.nssa`) over its exact 512-byte
request layout, including constant-time XOR/OR BLAKE3 digest equality and symlink
confinement, and proves:
1. `mantle_seal_zero_nix_enforced`: Zero-Nix is enforced by default (`flags = 0`, unless
   `ALLOW_NIX_BINARY` opt-out bit 0 is explicitly set), forcing `closure_has_nix_binary = 0`
2. `mantle_seal_double_build_distinct_and_equal`: Double-Build is enforced by default
   (`flags = 0`, unless `ALLOW_SINGLE_BUILD` opt-out bit 1 is explicitly set), forcing two
   distinct non-zero builders with bit-identical 256-bit NAR digests
3. `mantle_seal_symlink_confined_to_store_or_dev_null`: any non-empty symlink target is
   strictly `/dev/null` or `/nix/store/<entry>` (the byte after `/nix/store/` is neither `/`
   nor `.`, so the store root aliases `/nix/store/.`, `/nix/store//` and `/nix/store/./` are
   refused) and contains zero `..` traversal. The `..` rule is conservative: it also refuses
   legal names such as `/nix/store/a..b` (`-10`).
4. `mantle_seal_rejects_dev_null2`: `/dev/null2` is neither `/dev/null` nor a
   `/nix/store/` path (and is rejected by `evalMantleSeal`)

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`.

## Scope (audit L1/L2, 2026-12-20)

The `eval…` function below is a hand-written Lean model of the `.nssa` kernel. Nothing in
Lean connects it to the `.nssa` program, the StoreWorld semantics or either ISA's bytes; the
model/kernel correspondence is differential-test evidence only. The laws are input validation
over request fields the caller supplies (signature flags, shard IDs, clocks, nonces, digests,
channel counts); a security claim about what those fields measure needs a composition theorem
with whatever produces them.
-/

namespace FleetMantleSealProof

/-- 32-byte (256-bit) BLAKE3 NAR digest represented as 4 little-endian `u64` words,
matching `%req[16..48)` and `%req[48..80)` in `mantle_seal_verify.nssa`. -/
structure NarDigest where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  deriving DecidableEq, Repr

/-- Exact 512-byte request descriptor + length/flags arguments for `mantle_seal_verify`. -/
structure MantleSealInput where
  req_len : Int
  builder_a : UInt64
  builder_b : UInt64
  nar_a : NarDigest
  nar_b : NarDigest
  uki_pcr_verified : UInt64
  closure_has_nix_binary : UInt64
  sig_verified : UInt64
  reserved0 : UInt64
  reserved1 : UInt64
  symlink_bytes : List UInt8
  flags : UInt64
  deriving DecidableEq, Repr

/-- Exact byte encoding of `"/dev/null"` (9 bytes). -/
def devNullBytes : List UInt8 :=
  [47, 100, 101, 118, 47, 110, 117, 108, 108]

/-- Exact byte encoding of `"/dev/null2"` (10 bytes, adversarial prefix bypass test). -/
def devNull2Bytes : List UInt8 :=
  [47, 100, 101, 118, 47, 110, 117, 108, 108, 50]

/-- Exact byte encoding of `"/nix/store/"` (11 bytes). -/
def nixStorePrefixBytes : List UInt8 :=
  [47, 110, 105, 120, 47, 115, 116, 111, 114, 101, 47]

/-- The byte after `"/nix/store/"` (index 11) starts a store entry: it exists and is neither
`/` (`47`) nor `.` (`46`), so `/nix/store/.`, `/nix/store//` and `/nix/store/./` (all the store
root) are refused (`kernels/fleet/mantle_seal_verify.nssa`, `%n11`). -/
def storeEntryStartOk : List UInt8 → Bool
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: c :: _ =>
    decide (c ≠ 47) && decide (c ≠ 46)
  | _ => false

/-- Predicate: `bs` is `"/nix/store/"` followed by a store entry: length `≥ 12`, the 11-byte
prefix, and an entry byte that is neither `/` nor `.` (see `storeEntryStartOk`). -/
def isNixStorePrefix (bs : List UInt8) : Prop :=
  bs.length ≥ 12 ∧ bs.take 11 = nixStorePrefixBytes ∧ storeEntryStartOk bs = true

/-- Predicate: `bs` contains two consecutive ASCII `.` (`0x2E = 46`) bytes (`".."`). -/
def hasDotDot : List UInt8 → Prop
  | [] => False
  | [_] => False
  | a :: b :: rest => (a = 46 ∧ b = 46) ∨ hasDotDot (b :: rest)

/-- Constant-time XOR/OR accumulation across all 4 `u64` words of `nar_a` vs `nar_b`
(lines 123-129 of `mantle_seal_verify.nssa`). -/
def ctDigestDiff (a b : NarDigest) : UInt64 :=
  ((a.w0 ^^^ b.w0) ||| (a.w1 ^^^ b.w1)) ||| ((a.w2 ^^^ b.w2) ||| (a.w3 ^^^ b.w3))

/-- Constant-time XOR/OR byte-list comparison over matching lengths. -/
def ctBytesDiff : List UInt8 → List UInt8 → UInt8
  | [], [] => 0
  | a :: as, b :: bs => (a ^^^ b) ||| ctBytesDiff as bs
  | _, _ => 1

/-- Byte-by-byte symlink scanner matching lines 168-202 of `mantle_seal_verify.nssa`:
- Rejects any NUL (`0x00`), ASCII control byte (`< 0x20 = 32`), or DEL (`0x7F = 127`) with `-9`
- Rejects any `..` (consecutive `0x2E = 46` bytes) with `-10`, conservatively including legal
  names such as `/nix/store/a..b` -/
def scanSymlinkLoop : List UInt8 → UInt8 → Int
  | [], _ => 0
  | ch :: rest, prev =>
    if ch < 32 ∨ ch = 127 then
      -9
    else if prev = 46 ∧ ch = 46 then
      -10
    else
      scanSymlinkLoop rest ch

def scanSymlink (bs : List UInt8) : Int :=
  scanSymlinkLoop bs 0

/-- Hand-written model of `kernels/fleet/mantle_seal_verify.nssa` (not linked to its bytes).
FAIL-CLOSED DEFAULT: `flags = 0` enforces BOTH Zero-Nix (`(flags &&& 1) = 0`) AND
Double-Build (`(flags &&& 2) = 0`). Unknown upper flag bits (`flags > 3`) fail closed `-12`. -/
def evalMantleSeal (inp : MantleSealInput) : Int :=
  if inp.req_len = 512 then
    if inp.flags ≤ 3 then
      if inp.builder_a ≠ 0 ∧
         ((inp.flags &&& 2) ≠ 0 ∨ (inp.builder_b ≠ 0 ∧ inp.builder_a ≠ inp.builder_b)) then
        if (inp.flags &&& 2) ≠ 0 ∨ ctDigestDiff inp.nar_a inp.nar_b = 0 then
          if inp.uki_pcr_verified = 1 then
            if (inp.flags &&& 1) ≠ 0 ∨ inp.closure_has_nix_binary = 0 then
              if inp.symlink_bytes.length ≤ 384 then
                if inp.sig_verified = 1 then
                  if (inp.reserved0 ||| inp.reserved1) = 0 then
                    if inp.symlink_bytes.length = 0 then
                      0
                    else if scanSymlink inp.symlink_bytes = 0 then
                      if inp.symlink_bytes.length = 9 then
                        if ctBytesDiff inp.symlink_bytes devNullBytes = 0 then 0 else -11
                      else if inp.symlink_bytes.length ≥ 12 then
                        if ctBytesDiff (inp.symlink_bytes.take 11) nixStorePrefixBytes = 0 then
                          if storeEntryStartOk inp.symlink_bytes = true then 0 else -11
                        else -11
                      else
                        -11
                    else
                      scanSymlink inp.symlink_bytes
                  else -8
                else -7
              else -6
            else -5
          else -4
        else -3
      else -2
    else -12
  else -1

/-! ### Bit-level soundness lemmas for constant-time XOR/OR equality checks -/

private theorem uint64_eq_of_toNat {x y : UInt64} (h : x.toNat = y.toNat) : x = y := by
  cases x with | ofBitVec xb =>
  cases y with | ofBitVec yb =>
  cases xb with | ofFin xf =>
  cases yb with | ofFin yf =>
  cases xf with | mk xn hx =>
  cases yf with | mk yn hy =>
  simp only [UInt64.toNat, BitVec.toNat] at h
  subst h
  rfl

private theorem uint8_eq_of_toNat {x y : UInt8} (h : x.toNat = y.toNat) : x = y := by
  cases x with | ofBitVec xb =>
  cases y with | ofBitVec yb =>
  cases xb with | ofFin xf =>
  cases yb with | ofFin yf =>
  cases xf with | mk xn hx =>
  cases yf with | mk yn hy =>
  simp only [UInt8.toNat, BitVec.toNat] at h
  subst h
  rfl

private theorem uint64_or_eq_zero {x y : UInt64} (h : (x ||| y) = 0) :
    x = 0 ∧ y = 0 := by
  have hnat : (x.toNat ||| y.toNat) = 0 := by
    have h0 := congrArg UInt64.toNat h
    rw [UInt64.toNat_or] at h0
    exact h0
  constructor
  · apply uint64_eq_of_toNat
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => n.testBit i) hnat
    rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
    rw [hi.1]
    exact (Nat.zero_testBit i).symm
  · apply uint64_eq_of_toNat
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => n.testBit i) hnat
    rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
    rw [hi.2]
    exact (Nat.zero_testBit i).symm

private theorem uint64_xor_eq_zero {x y : UInt64} (h : (x ^^^ y) = 0) :
    x = y := by
  have hnat : (x.toNat ^^^ y.toNat) = 0 := by
    have h0 := congrArg UInt64.toNat h
    rw [UInt64.toNat_xor] at h0
    exact h0
  apply uint64_eq_of_toNat
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun n => n.testBit i) hnat
  rw [Nat.testBit_xor, Nat.zero_testBit] at hi
  cases h1 : x.toNat.testBit i <;> cases h2 : y.toNat.testBit i <;> simp [h1, h2] at hi ⊢

private theorem uint8_or_eq_zero {x y : UInt8} (h : (x ||| y) = 0) :
    x = 0 ∧ y = 0 := by
  have hnat : (x.toNat ||| y.toNat) = 0 := by
    have h0 := congrArg UInt8.toNat h
    rw [UInt8.toNat_or] at h0
    exact h0
  constructor
  · apply uint8_eq_of_toNat
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => n.testBit i) hnat
    rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
    rw [hi.1]
    exact (Nat.zero_testBit i).symm
  · apply uint8_eq_of_toNat
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => n.testBit i) hnat
    rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
    rw [hi.2]
    exact (Nat.zero_testBit i).symm

private theorem uint8_xor_eq_zero {x y : UInt8} (h : (x ^^^ y) = 0) :
    x = y := by
  have hnat : (x.toNat ^^^ y.toNat) = 0 := by
    have h0 := congrArg UInt8.toNat h
    rw [UInt8.toNat_xor] at h0
    exact h0
  apply uint8_eq_of_toNat
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun n => n.testBit i) hnat
  rw [Nat.testBit_xor, Nat.zero_testBit] at hi
  cases h1 : x.toNat.testBit i <;> cases h2 : y.toNat.testBit i <;> simp [h1, h2] at hi ⊢

/-- Constant-time 4-word XOR/OR digest diff is `0` iff the two 256-bit digests are equal. -/
theorem ctDigestDiff_eq_zero_iff (a b : NarDigest) :
    ctDigestDiff a b = 0 ↔ a = b := by
  constructor
  · intro h
    unfold ctDigestDiff at h
    have ⟨h01, h23⟩ := uint64_or_eq_zero h
    have ⟨h0, h1⟩ := uint64_or_eq_zero h01
    have ⟨h2, h3⟩ := uint64_or_eq_zero h23
    have hw0 := uint64_xor_eq_zero h0
    have hw1 := uint64_xor_eq_zero h1
    have hw2 := uint64_xor_eq_zero h2
    have hw3 := uint64_xor_eq_zero h3
    cases a; cases b
    simp only at hw0 hw1 hw2 hw3
    subst hw0 hw1 hw2 hw3
    rfl
  · intro h
    subst h
    unfold ctDigestDiff
    have hSelf : ∀ w : UInt64, (w ^^^ w) = 0 := by
      intro w
      apply uint64_eq_of_toNat
      apply Nat.eq_of_testBit_eq
      intro i
      rw [UInt64.toNat_xor, Nat.testBit_xor, Bool.xor_self]
      exact (Nat.zero_testBit i).symm
    simp [hSelf]

/-- Constant-time byte-list XOR/OR diff is `0` only if the two byte lists are identical. -/
private theorem ctBytesDiff_eq_zero_imp :
    ∀ (xs ys : List UInt8), ctBytesDiff xs ys = 0 → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [ctBytesDiff] at h
  | _ :: _, [], h => by simp [ctBytesDiff] at h
  | x :: xs, y :: ys, h => by
    unfold ctBytesDiff at h
    have ⟨hHead, hTail⟩ := uint8_or_eq_zero h
    have hEq := uint8_xor_eq_zero hHead
    have hRest := ctBytesDiff_eq_zero_imp xs ys hTail
    rw [hEq, hRest]

/-- Inductive invariant for `scanSymlinkLoop`: returning `0` guarantees no `..` traversal,
no control/NUL byte (`< 0x20`), and no DEL byte (`0x7F = 127`). -/
private theorem scanSymlinkLoop_clean :
    ∀ (bs : List UInt8) (prev : UInt8),
      scanSymlinkLoop bs prev = 0 →
      (∀ h t, bs = h :: t → ¬ (prev = 46 ∧ h = 46)) ∧
      ¬ hasDotDot bs ∧
      (∀ b ∈ bs, 32 ≤ b ∧ b ≠ 127)
  | [], _, _ =>
    ⟨fun _ _ h => (nomatch h), fun h => h, fun _ h => (nomatch h)⟩
  | ch :: rest, prev, h => by
    unfold scanSymlinkLoop at h
    split at h
    · contradiction
    · rename_i hNotForbidden
      split at h
      · contradiction
      · rename_i hNotPair
        have ih := scanSymlinkLoop_clean rest ch h
        have hNotCtrl : ¬ (ch < 32) := fun hc => hNotForbidden (Or.inl hc)
        have hChNeDel : ch ≠ 127 := fun hd => hNotForbidden (Or.inr hd)
        have hChGe : 32 ≤ ch := by
          rw [UInt8.le_iff_toNat_le]
          rw [UInt8.lt_iff_toNat_lt] at hNotCtrl
          exact Nat.le_of_not_lt hNotCtrl
        refine ⟨?_, ?_, ?_⟩
        · intro h' t' hEq
          cases hEq
          exact hNotPair
        · intro hDD
          cases rest with
          | nil => exact hDD
          | cons ch2 rest2 =>
            rcases hDD with hFirst | hLater
            · exact ih.1 ch2 rest2 rfl hFirst
            · exact ih.2.1 hLater
        · intro b hb
          cases hb with
          | head => exact ⟨hChGe, hChNeDel⟩
          | tail _ hMem => exact ih.2.2 b hMem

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

/-! ### Main Fleet Security Theorems -/

/-- Theorem 1 (Zero-Nix Closure Invariant — Enforced by Default when `flags = 0`):
Whenever `ALLOW_NIX_BINARY` (flag bit 0) is NOT set (`(inp.flags &&& 1) = 0`), any admitted
seal guarantees `closure_has_nix_binary = 0`. -/
theorem mantle_seal_zero_nix_enforced (inp : MantleSealInput)
    (h : evalMantleSeal inp = 0) (hFlag : (inp.flags &&& 1) = 0) :
    inp.closure_has_nix_binary = 0 := by
  unfold evalMantleSeal at h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨hZeroNix, _⟩ := ite_eq_zero_of_ne (by decide) h
  rcases hZeroNix with hFlagNe | hZero
  · exact absurd hFlag hFlagNe
  · exact hZero

/-- Theorem 2 (Double-Build Reproducibility & Builder Separation — Enforced by Default when `flags = 0`):
Whenever `ALLOW_SINGLE_BUILD` (flag bit 1) is NOT set (`(inp.flags &&& 2) = 0`), any admitted
seal guarantees two distinct non-zero builders (`builder_a ≠ 0`, `builder_b ≠ 0`,
`builder_a ≠ builder_b`) and bit-identical 256-bit NAR digests (`nar_a = nar_b`). -/
theorem mantle_seal_double_build_distinct_and_equal (inp : MantleSealInput)
    (h : evalMantleSeal inp = 0) (hFlag : (inp.flags &&& 2) = 0) :
    inp.builder_a ≠ 0 ∧ inp.builder_b ≠ 0 ∧ inp.builder_a ≠ inp.builder_b ∧
    inp.nar_a = inp.nar_b := by
  unfold evalMantleSeal at h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨hBuilders, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨hDigest, _⟩ := ite_eq_zero_of_ne (by decide) h
  have hB : inp.builder_b ≠ 0 ∧ inp.builder_a ≠ inp.builder_b := by
    rcases hBuilders.2 with hFlagNe | hOk
    · exact absurd hFlag hFlagNe
    · exact hOk
  have hDiffZero : ctDigestDiff inp.nar_a inp.nar_b = 0 := by
    rcases hDigest with hFlagNe | hEq
    · exact absurd hFlag hFlagNe
    · exact hEq
  have hNarEq : inp.nar_a = inp.nar_b := (ctDigestDiff_eq_zero_iff inp.nar_a inp.nar_b).mp hDiffZero
  exact ⟨hBuilders.1, hB.1, hB.2, hNarEq⟩

/-- Theorem 2b (Fail-Closed Default `flags = 0`): Default `flags = 0` enforces BOTH
Zero-Nix AND Double-Build with distinct builders and bit-identical NAR digests. -/
theorem mantle_seal_default_flags_enforces_both (inp : MantleSealInput)
    (h : evalMantleSeal inp = 0) (hDef : inp.flags = 0) :
    inp.closure_has_nix_binary = 0 ∧
    inp.builder_a ≠ 0 ∧ inp.builder_b ≠ 0 ∧ inp.builder_a ≠ inp.builder_b ∧
    inp.nar_a = inp.nar_b := by
  have h1 : (inp.flags &&& 1) = 0 := by rw [hDef]; decide
  have h2 : (inp.flags &&& 2) = 0 := by rw [hDef]; decide
  exact ⟨mantle_seal_zero_nix_enforced inp h h1,
         mantle_seal_double_build_distinct_and_equal inp h h2⟩

/-- Theorem 2c (Unknown Flag Bits Fail Closed): Any `flags > 3` is never admitted. -/
theorem mantle_seal_unknown_flags_rejected (inp : MantleSealInput)
    (hBad : ¬ (inp.flags ≤ 3)) :
    evalMantleSeal inp ≠ 0 := by
  intro h
  unfold evalMantleSeal at h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨hLe, _⟩ := ite_eq_zero_of_ne (by decide) h
  exact hBad hLe

/-- Theorem 3 (Symlink Confinement & Anti-Traversal): Any admitted seal with a non-empty
symlink target confines it strictly to `/dev/null` or `/nix/store/<non-empty>` and
forbids any `..` traversal sequence. -/
theorem mantle_seal_symlink_confined_to_store_or_dev_null (inp : MantleSealInput)
    (h : evalMantleSeal inp = 0) (hNonEmpty : inp.symlink_bytes.length > 0) :
    (inp.symlink_bytes = devNullBytes ∨ isNixStorePrefix inp.symlink_bytes) ∧
    ¬ hasDotDot inp.symlink_bytes := by
  unfold evalMantleSeal at h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have hNeZero : inp.symlink_bytes.length ≠ 0 := Nat.ne_of_gt hNonEmpty
  rw [ite_neg hNeZero] at h
  by_cases hScan : scanSymlink inp.symlink_bytes = 0
  · rw [ite_pos hScan] at h
    have hNoDD : ¬ hasDotDot inp.symlink_bytes :=
      (scanSymlinkLoop_clean inp.symlink_bytes 0 hScan).2.1
    by_cases hLen9 : inp.symlink_bytes.length = 9
    · rw [ite_pos hLen9] at h
      have ⟨hDiff, _⟩ := ite_eq_zero_of_ne (by decide) h
      exact ⟨Or.inl (ctBytesDiff_eq_zero_imp inp.symlink_bytes devNullBytes hDiff), hNoDD⟩
    · rw [ite_neg hLen9] at h
      have ⟨hGe12, h⟩ := ite_eq_zero_of_ne (by decide) h
      have ⟨hDiff, h⟩ := ite_eq_zero_of_ne (by decide) h
      have ⟨hStart, _⟩ := ite_eq_zero_of_ne (by decide) h
      exact ⟨Or.inr ⟨hGe12,
        ctBytesDiff_eq_zero_imp (inp.symlink_bytes.take 11) nixStorePrefixBytes hDiff, hStart⟩,
        hNoDD⟩
  · rw [ite_neg hScan] at h
    exact absurd h hScan

/-- Theorem 4a (Negative Control — `/dev/null2` Escape Rejected):
`"/dev/null2"` is strictly distinct from `"/dev/null"` and does NOT satisfy `isNixStorePrefix`. -/
theorem mantle_seal_rejects_dev_null2 :
    devNull2Bytes ≠ devNullBytes ∧ ¬ isNixStorePrefix devNull2Bytes := by
  constructor
  · decide
  · intro ⟨hLen, _⟩
    simp [devNull2Bytes] at hLen

/-- Theorem 4b (End-to-End `/dev/null2` Rejection): No input targeting `/dev/null2`
can ever be admitted by `evalMantleSeal`. -/
theorem mantle_seal_eval_rejects_dev_null2 (inp : MantleSealInput)
    (hSym : inp.symlink_bytes = devNull2Bytes) :
    evalMantleSeal inp ≠ 0 := by
  intro h
  have hPos : inp.symlink_bytes.length > 0 := by rw [hSym]; decide
  have ⟨hConf, _⟩ := mantle_seal_symlink_confined_to_store_or_dev_null inp h hPos
  rw [hSym] at hConf
  have ⟨hNe, hNotNix⟩ := mantle_seal_rejects_dev_null2
  rcases hConf with hEq | hNix
  · exact hNe hEq
  · exact hNotNix hNix

/-- Theorem 4c (Negative Control — store root aliases rejected, audit L3): `/nix/store/.`,
`/nix/store//` and `/nix/store/./` name the store root, not a store entry. -/
theorem mantle_seal_rejects_store_root_aliases :
    ¬ isNixStorePrefix (nixStorePrefixBytes ++ [46]) ∧
    ¬ isNixStorePrefix (nixStorePrefixBytes ++ [47]) ∧
    ¬ isNixStorePrefix (nixStorePrefixBytes ++ [46, 47]) := by
  unfold isNixStorePrefix
  decide

/-- Theorem 4d (End-to-End store root rejection): no input whose symlink names the store
root through `/nix/store/.` or `/nix/store//` is admitted by `evalMantleSeal`. -/
theorem mantle_seal_eval_rejects_store_root (inp : MantleSealInput)
    (hSym : inp.symlink_bytes = nixStorePrefixBytes ++ [46] ∨
      inp.symlink_bytes = nixStorePrefixBytes ++ [47]) :
    evalMantleSeal inp ≠ 0 := by
  intro h
  have ⟨hDot, hSlash, _⟩ := mantle_seal_rejects_store_root_aliases
  rcases hSym with hS | hS
  · have hPos : inp.symlink_bytes.length > 0 := by rw [hS]; decide
    have ⟨hConf, _⟩ := mantle_seal_symlink_confined_to_store_or_dev_null inp h hPos
    rw [hS] at hConf
    rcases hConf with hEq | hNix
    · exact absurd hEq (by decide)
    · exact hDot hNix
  · have hPos : inp.symlink_bytes.length > 0 := by rw [hS]; decide
    have ⟨hConf, _⟩ := mantle_seal_symlink_confined_to_store_or_dev_null inp h hPos
    rw [hS] at hConf
    rcases hConf with hEq | hNix
    · exact absurd hEq (by decide)
    · exact hSlash hNix

/-- Short-name alias for `.npkg` v3 `NPTB` 63-byte `target_root` wire slot, directly
backed by `mantle_seal_symlink_confined_to_store_or_dev_null`. -/
theorem mantle_seal_symlink_confined (inp : MantleSealInput)
    (h : evalMantleSeal inp = 0) (hNonEmpty : inp.symlink_bytes.length > 0) :
    (inp.symlink_bytes = devNullBytes ∨ isNixStorePrefix inp.symlink_bytes) ∧
    ¬ hasDotDot inp.symlink_bytes :=
  mantle_seal_symlink_confined_to_store_or_dev_null inp h hNonEmpty

/-- Bonus: Every admitted seal contains zero NUL, ASCII control characters (`< 0x20`),
or DEL (`0x7F = 127`) bytes in its symlink target bytes. -/
theorem mantle_seal_symlink_no_control_bytes (inp : MantleSealInput)
    (h : evalMantleSeal inp = 0) :
    ∀ b ∈ inp.symlink_bytes, 32 ≤ b ∧ b ≠ 127 := by
  unfold evalMantleSeal at h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  have ⟨_, h⟩ := ite_eq_zero_of_ne (by decide) h
  by_cases hZeroLen : inp.symlink_bytes.length = 0
  · rw [List.length_eq_zero_iff] at hZeroLen
    rw [hZeroLen]
    intro _ hm
    cases hm
  · rw [ite_neg hZeroLen] at h
    by_cases hScan : scanSymlink inp.symlink_bytes = 0
    · exact (scanSymlinkLoop_clean inp.symlink_bytes 0 hScan).2.2
    · rw [ite_neg hScan] at h
      exact absurd h hScan

/-- Negative control: Any symlink target containing DEL (`0x7F = 127`) is never admitted. -/
theorem mantle_seal_eval_rejects_del (inp : MantleSealInput)
    (hDel : (127 : UInt8) ∈ inp.symlink_bytes) :
    evalMantleSeal inp ≠ 0 := by
  intro h
  exact (mantle_seal_symlink_no_control_bytes inp h 127 hDel).2 rfl

/-- Non-vacuity witness: a valid double-built Zero-Nix seal with default `flags := 0`
and `/dev/null` mask symlink is admitted (`= 0`). -/
theorem mantle_seal_non_vacuous :
    ∃ inp : MantleSealInput, evalMantleSeal inp = 0 :=
  ⟨{ req_len := 512
     builder_a := 1
     builder_b := 2
     nar_a := { w0 := 0x11, w1 := 0x22, w2 := 0x33, w3 := 0x44 }
     nar_b := { w0 := 0x11, w1 := 0x22, w2 := 0x33, w3 := 0x44 }
     uki_pcr_verified := 1
     closure_has_nix_binary := 0
     sig_verified := 1
     reserved0 := 0
     reserved1 := 0
     symlink_bytes := devNullBytes
     flags := 0 }, rfl⟩

/-- Non-vacuity witness for the store rule: `/nix/store/a` (a real entry byte) is admitted
with fail-closed default `flags := 0`. -/
theorem mantle_seal_store_entry_non_vacuous :
    ∃ inp : MantleSealInput, inp.symlink_bytes = nixStorePrefixBytes ++ [97] ∧
      evalMantleSeal inp = 0 :=
  ⟨{ req_len := 512
     builder_a := 1
     builder_b := 2
     nar_a := { w0 := 0x11, w1 := 0x22, w2 := 0x33, w3 := 0x44 }
     nar_b := { w0 := 0x11, w1 := 0x22, w2 := 0x33, w3 := 0x44 }
     uki_pcr_verified := 1
     closure_has_nix_binary := 0
     sig_verified := 1
     reserved0 := 0
     reserved1 := 0
     symlink_bytes := nixStorePrefixBytes ++ [97]
     flags := 0 }, rfl, by decide⟩

#print axioms mantle_seal_zero_nix_enforced
#print axioms mantle_seal_double_build_distinct_and_equal
#print axioms mantle_seal_default_flags_enforces_both
#print axioms mantle_seal_unknown_flags_rejected
#print axioms mantle_seal_symlink_confined_to_store_or_dev_null
#print axioms mantle_seal_symlink_confined
#print axioms mantle_seal_rejects_dev_null2
#print axioms mantle_seal_eval_rejects_dev_null2
#print axioms mantle_seal_rejects_store_root_aliases
#print axioms mantle_seal_eval_rejects_store_root
#print axioms mantle_seal_store_entry_non_vacuous
#print axioms mantle_seal_symlink_no_control_bytes
#print axioms mantle_seal_eval_rejects_del
#print axioms mantle_seal_non_vacuous

end FleetMantleSealProof
