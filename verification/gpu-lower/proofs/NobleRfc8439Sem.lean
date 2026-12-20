/-
  NobleRfc8439Sem.lean
  ====================
  Pure Lean 4.35 Formalization & Machine-Code Certification for IETF RFC 8439
  ChaCha20-Poly1305 AEAD:
    1. Exact RFC 8439 ChaCha20 quarter-round, 20-round block function, and XOR stream
       with universal involution (`chacha20Xor_involution`) and RFC 8439 §2.3.2 vector proof.
    2. Exact RFC 8439 Poly1305 (`mod (2^130 - 5)`, r-clamping idempotence & bound,
       branch-free constant-time XOR-OR tag comparison `ctTagEq_iff_eq`) and RFC 8439 §2.5.2
       vector proof.
    3. Exact RFC 8439 AEAD_CHACHA20_POLY1305 seal/open with universal round-trip
       (`aead_roundtrip`), tag-tamper fail-closed rejection (`aead_tag_tamper_fails_closed`),
       guaranteed zero plaintext output on rejection (`aead_open_reject_zero_output`),
       and RFC 8439 §2.8.2 seal/open/tamper vector proofs.
    4. Zero-gap `X86_64StoreWorldSem` machine-code certification of compiled
       `kernels/crypto/rfc8439_ct_verify.nssa` (exact 436-byte `noble-lower compile-store-world`
       output, 136 B static stack): `validateStoreWorldLinked`, `checkStoreWorldSafe`,
       `ExecStoreWorldLinked` end-to-end hardware refinement, and constructive non-vacuity.

  Verification Discipline:
    - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
    - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
    - Passes `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`, and
      `leanchecker-paranoid --fresh`.
-/

import X86_64StoreWorldSem

namespace NobleRfc8439Sem

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem

set_option maxRecDepth 4096

/-! ============================================================================
    SECTION 1: Exact RFC 8439 ChaCha20 Specification (§2.1 - §2.4)
    ============================================================================ -/

def mask32 : Nat := 4294967296

@[inline] def add32 (a b : Nat) : Nat := (a + b) % mask32

@[inline] def rotl32 (x n : Nat) : Nat :=
  let v := x % mask32
  ((v <<< n) % mask32) ||| (v >>> (32 - n))

/-- RFC 8439 §2.1 Quarter-Round on four 32-bit words `(a, b, c, d)`. -/
def chachaQuarterRound (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  let a := add32 a b; let d := rotl32 (d ^^^ a) 16
  let c := add32 c d; let b := rotl32 (b ^^^ c) 12
  let a := add32 a b; let d := rotl32 (d ^^^ a) 8
  let c := add32 c d; let b := rotl32 (b ^^^ c) 7
  (a, b, c, d)

/-- Flat 16-word ChaCha20 state (O(1) kernel reduction, zero list-index recursion). -/
structure ChaChaState where
  s0  : Nat
  s1  : Nat
  s2  : Nat
  s3  : Nat
  s4  : Nat
  s5  : Nat
  s6  : Nat
  s7  : Nat
  s8  : Nat
  s9  : Nat
  s10 : Nat
  s11 : Nat
  s12 : Nat
  s13 : Nat
  s14 : Nat
  s15 : Nat
  deriving DecidableEq, Repr

/-- One RFC 8439 §2.3 double-round (4 column QRs followed by 4 diagonal QRs). -/
def chachaDoubleRound (st : ChaChaState) : ChaChaState :=
  let (c0, c4, c8, c12)  := chachaQuarterRound st.s0 st.s4 st.s8 st.s12
  let (c1, c5, c9, c13)  := chachaQuarterRound st.s1 st.s5 st.s9 st.s13
  let (c2, c6, c10, c14) := chachaQuarterRound st.s2 st.s6 st.s10 st.s14
  let (c3, c7, c11, c15) := chachaQuarterRound st.s3 st.s7 st.s11 st.s15
  let (d0, d5, d10, d15) := chachaQuarterRound c0 c5 c10 c15
  let (d1, d6, d11, d12) := chachaQuarterRound c1 c6 c11 c12
  let (d2, d7, d8, d13)  := chachaQuarterRound c2 c7 c8 c13
  let (d3, d4, d9, d14)  := chachaQuarterRound c3 c4 c9 c14
  { s0 := d0, s1 := d1, s2 := d2, s3 := d3
    s4 := d4, s5 := d5, s6 := d6, s7 := d7
    s8 := d8, s9 := d9, s10 := d10, s11 := d11
    s12 := d12, s13 := d13, s14 := d14, s15 := d15 }

def chacha20Rounds : Nat → ChaChaState → ChaChaState
  | 0, st => st
  | n + 1, st => chacha20Rounds n (chachaDoubleRound st)

def chachaAddState (a b : ChaChaState) : ChaChaState :=
  { s0 := add32 a.s0 b.s0,   s1 := add32 a.s1 b.s1
    s2 := add32 a.s2 b.s2,   s3 := add32 a.s3 b.s3
    s4 := add32 a.s4 b.s4,   s5 := add32 a.s5 b.s5
    s6 := add32 a.s6 b.s6,   s7 := add32 a.s7 b.s7
    s8 := add32 a.s8 b.s8,   s9 := add32 a.s9 b.s9
    s10 := add32 a.s10 b.s10, s11 := add32 a.s11 b.s11
    s12 := add32 a.s12 b.s12, s13 := add32 a.s13 b.s13
    s14 := add32 a.s14 b.s14, s15 := add32 a.s15 b.s15 }

def byteAt (xs : List Nat) (i : Nat) : Nat := (xs.getD i 0) % 256

def readLe32 (xs : List Nat) (off : Nat) : Nat :=
  byteAt xs off
    + (byteAt xs (off + 1) <<< 8)
    + (byteAt xs (off + 2) <<< 16)
    + (byteAt xs (off + 3) <<< 24)

def writeLe32 (w : Nat) : List Nat :=
  [w % 256, (w >>> 8) % 256, (w >>> 16) % 256, (w >>> 24) % 256]

def writeLe64 (w : Nat) : List Nat :=
  writeLe32 (w % mask32) ++ writeLe32 (w >>> 32)

/-- RFC 8439 §2.3 initial state matrix from 32-byte key, 32-bit counter, 12-byte nonce. -/
def chachaInitState (key : List Nat) (counter : Nat) (nonce : List Nat) : ChaChaState :=
  { s0  := 0x61707865, s1  := 0x3320646e, s2  := 0x79622d32, s3  := 0x6b206574
    s4  := readLe32 key 0,   s5  := readLe32 key 4
    s6  := readLe32 key 8,   s7  := readLe32 key 12
    s8  := readLe32 key 16,  s9  := readLe32 key 20
    s10 := readLe32 key 24,  s11 := readLe32 key 28
    s12 := counter % mask32
    s13 := readLe32 nonce 0, s14 := readLe32 nonce 4, s15 := readLe32 nonce 8 }

def chachaSerialize (st : ChaChaState) : List Nat :=
  writeLe32 st.s0 ++ writeLe32 st.s1 ++ writeLe32 st.s2 ++ writeLe32 st.s3 ++
  writeLe32 st.s4 ++ writeLe32 st.s5 ++ writeLe32 st.s6 ++ writeLe32 st.s7 ++
  writeLe32 st.s8 ++ writeLe32 st.s9 ++ writeLe32 st.s10 ++ writeLe32 st.s11 ++
  writeLe32 st.s12 ++ writeLe32 st.s13 ++ writeLe32 st.s14 ++ writeLe32 st.s15

/-- RFC 8439 §2.3 20-round ChaCha20 block function (64 output bytes). -/
def chacha20Block (key : List Nat) (counter : Nat) (nonce : List Nat) : List Nat :=
  let init := chachaInitState key counter nonce
  let worked := chacha20Rounds 10 init
  chachaSerialize (chachaAddState worked init)

def xorByteLists : List Nat → List Nat → List Nat
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => ((a % 256) ^^^ (b % 256)) :: xorByteLists as bs

def chacha20KeystreamAux (key nonce : List Nat) (ctr : Nat) : Nat → List Nat
  | 0 => []
  | blocks + 1 => chacha20Block key ctr nonce ++ chacha20KeystreamAux key nonce (ctr + 1) blocks

def chacha20Keystream (key : List Nat) (counter : Nat) (nonce : List Nat) (len : Nat) : List Nat :=
  let blocks := (len + 63) / 64
  (chacha20KeystreamAux key nonce counter blocks).take len

/-- RFC 8439 §2.4 ChaCha20 encryption / decryption (XOR with keystream). -/
def chacha20Xor (key : List Nat) (counter : Nat) (nonce msg : List Nat) : List Nat :=
  xorByteLists msg (chacha20Keystream key counter nonce msg.length)

private theorem writeLe32_len (w : Nat) : (writeLe32 w).length = 4 := rfl

private theorem chacha20Block_len (key : List Nat) (ctr : Nat) (nonce : List Nat) :
    (chacha20Block key ctr nonce).length = 64 := by
  unfold chacha20Block chachaSerialize
  simp [writeLe32_len]

private theorem chacha20KeystreamAux_len (key nonce : List Nat) (ctr n : Nat) :
    (chacha20KeystreamAux key nonce ctr n).length = 64 * n := by
  induction n generalizing ctr with
  | zero => simp [chacha20KeystreamAux]
  | succ k ih =>
    simp [chacha20KeystreamAux, chacha20Block_len, ih]
    omega

theorem chacha20Keystream_len (key : List Nat) (ctr : Nat) (nonce : List Nat) (len : Nat) :
    (chacha20Keystream key ctr nonce len).length = len := by
  unfold chacha20Keystream
  rw [List.length_take, chacha20KeystreamAux_len]
  omega

private theorem xorByteLists_len (xs ys : List Nat) (h : xs.length ≤ ys.length) :
    (xorByteLists xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [xorByteLists]
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [xorByteLists, List.length_cons]
      rw [ih ys (by simpa using h)]

theorem chacha20Xor_len (key : List Nat) (ctr : Nat) (nonce msg : List Nat) :
    (chacha20Xor key ctr nonce msg).length = msg.length := by
  unfold chacha20Xor
  exact xorByteLists_len msg _ (by rw [chacha20Keystream_len]; exact Nat.le_refl _)

private theorem nat_xor_lt256 (a b : Nat) (ha : a < 256) (hb : b < 256) :
    (a ^^^ b) < 256 := by
  have ha' : a < 2 ^ 8 := ha
  have hb' : b < 2 ^ 8 := hb
  exact Nat.xor_lt_two_pow ha' hb'

private theorem xorByteLists_involution (xs ks : List Nat)
    (hlen : xs.length ≤ ks.length) (hbytes : ∀ b ∈ xs, b < 256) :
    xorByteLists (xorByteLists xs ks) ks = xs := by
  induction xs generalizing ks with
  | nil => simp [xorByteLists]
  | cons x xs ih =>
    cases ks with
    | nil => simp at hlen
    | cons k ks =>
      have hx : x < 256 := hbytes x (by simp)
      have hxs : ∀ b ∈ xs, b < 256 := fun b hb => hbytes b (by simp [hb])
      have hk : k % 256 < 256 := Nat.mod_lt k (by decide)
      have hxmod : x % 256 = x := Nat.mod_eq_of_lt hx
      have hxor_lt : (x ^^^ (k % 256)) < 256 := nat_xor_lt256 x (k % 256) hx hk
      have hxor_mod : (x ^^^ (k % 256)) % 256 = x ^^^ (k % 256) := Nat.mod_eq_of_lt hxor_lt
      simp only [xorByteLists, hxmod, hxor_mod]
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      congr 1
      exact ih ks (by simpa using hlen) hxs

/-- **Theorem (`chacha20Xor_involution`)**:
ChaCha20 encryption is an exact involution on all valid byte sequences. -/
theorem chacha20Xor_involution (key : List Nat) (ctr : Nat) (nonce msg : List Nat)
    (hbytes : ∀ b ∈ msg, b < 256) :
    chacha20Xor key ctr nonce (chacha20Xor key ctr nonce msg) = msg := by
  unfold chacha20Xor
  have hlen : (xorByteLists msg (chacha20Keystream key ctr nonce msg.length)).length = msg.length :=
    xorByteLists_len msg _ (by rw [chacha20Keystream_len]; exact Nat.le_refl _)
  rw [hlen]
  exact xorByteLists_involution msg _ (by rw [chacha20Keystream_len]; exact Nat.le_refl _) hbytes

/-! ============================================================================
    SECTION 2: Exact RFC 8439 Poly1305 Specification (§2.5)
    ============================================================================ -/

/-- The Poly1305 prime `p = 2^130 - 5`. -/
def poly1305Prime : Nat := (1 <<< 130) - 5

/-- RFC 8439 §2.5 128-bit `r`-clamping mask. -/
def poly1305ClampMask : Nat := 0x0ffffffc0ffffffc0ffffffc0fffffff

/-- Clamp the 16-byte `r` scalar per RFC 8439 §2.5. -/
def clampR (r : Nat) : Nat := r &&& poly1305ClampMask

theorem clampR_idempotent (r : Nat) : clampR (clampR r) = clampR r := by
  unfold clampR
  rw [Nat.and_assoc, Nat.and_self]

theorem clampR_lt_prime (r : Nat) : clampR r < poly1305Prime := by
  have hle : clampR r ≤ poly1305ClampMask := Nat.and_le_right
  have hlt : poly1305ClampMask < poly1305Prime := by decide
  exact Nat.lt_of_le_of_lt hle hlt

def leBytesToNat : List Nat → Nat
  | [] => 0
  | b :: bs => (b % 256) + (leBytesToNat bs <<< 8)

def natToLeBytes : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, v => (v % 256) :: natToLeBytes n (v >>> 8)

def poly1305Blocks : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, xs => xs.take 16 :: poly1305Blocks fuel (xs.drop 16)

def poly1305Loop (r : Nat) : Nat → List (List Nat) → Nat
  | acc, [] => acc
  | acc, blk :: rest =>
    let n := leBytesToNat (blk ++ [1])
    let acc' := ((acc + n) * r) % poly1305Prime
    poly1305Loop r acc' rest

/-- RFC 8439 §2.5 Poly1305 16-byte MAC over arbitrary message bytes. -/
def poly1305Mac (key msg : List Nat) : List Nat :=
  let r := clampR (leBytesToNat (key.take 16))
  let s := leBytesToNat ((key.drop 16).take 16)
  let blocks := poly1305Blocks (msg.length + 1) msg
  let a := poly1305Loop r 0 blocks
  natToLeBytes 16 (a + s)

private theorem natToLeBytes_len (n v : Nat) : (natToLeBytes n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ k ih => simp [natToLeBytes, ih]

theorem poly1305Mac_len (key msg : List Nat) : (poly1305Mac key msg).length = 16 :=
  natToLeBytes_len 16 _

/-- Branch-free constant-time XOR-OR accumulator across two byte lists. -/
def ctXorOr : List Nat → List Nat → Nat
  | [], [] => 0
  | a :: as, b :: bs => (a ^^^ b) ||| ctXorOr as bs
  | _, _ => 1

/-- Constant-time tag equality check (no early exit). -/
def ctTagEq (a b : List Nat) : Bool :=
  a.length == b.length && ctXorOr a b == 0

private theorem nat_or_eq_zero_iff (x y : Nat) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi := congrArg (fun n => Nat.testBit n i) h
      simp [Nat.testBit_or] at hi
      simp [hi.1]
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi := congrArg (fun n => Nat.testBit n i) h
      simp [Nat.testBit_or] at hi
      simp [hi.2]
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem nat_xor_eq_zero_iff (x y : Nat) : (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n => Nat.testBit n i) h
    simp [Nat.testBit_xor] at hi
    cases hx : Nat.testBit x i <;> cases hy : Nat.testBit y i <;> simp [hx, hy] at hi ⊢
  · rintro rfl
    exact Nat.xor_self x

private theorem ctXorOr_eq_zero_iff (a b : List Nat) (hlen : a.length = b.length) :
    ctXorOr a b = 0 ↔ a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => simp [ctXorOr]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [ctXorOr, nat_or_eq_zero_iff, nat_xor_eq_zero_iff]
      rw [ih ys (by simpa using hlen)]
      simp

/-- **Theorem (`ctTagEq_iff_eq`)**:
Constant-time XOR-OR tag comparison returns `true` if and only if the tags are equal. -/
theorem ctTagEq_iff_eq (a b : List Nat) : ctTagEq a b = true ↔ a = b := by
  unfold ctTagEq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hlen, hxor⟩
    exact (ctXorOr_eq_zero_iff a b hlen).mp hxor
  · rintro rfl
    exact ⟨rfl, (ctXorOr_eq_zero_iff a a rfl).mpr rfl⟩

/-! ============================================================================
    SECTION 3: Exact RFC 8439 AEAD_CHACHA20_POLY1305 (§2.8) & Security Theorems
    ============================================================================ -/

/-- Exact RFC 8439 §2.4 / §2.8 32-bit ChaCha20 data-block counter ceiling:
`(2^32 - 1) * 64 = 2^38 - 64 = 274,877,906,880` bytes.
Any plaintext exceeding this ceiling wraps the 32-bit ChaCha20 block counter from
`2^32 - 1` back to `0`, reusing Block 0 (the Poly1305 one-time key `aeadPoly1305Otk`)
as a keystream block and catastrophically breaking confidentiality + authenticity. -/
def maxAeadPtLen : Nat := (2 ^ 32 - 1) * 64

/-- Exact RFC 8439 §2.8 64-bit AAD length-field ceiling (`2^64`, matching `writeLe64`). -/
def maxAeadAadLen : Nat := 2 ^ 64

/-- RFC 8439 §2.4 / §2.8 length safety invariant preventing 32-bit ChaCha20 block-counter
wraparound into Block 0 (Poly1305 OTK) and 64-bit AAD length-field truncation. -/
def Rfc8439AeadLenOk (aad pt : List Nat) : Prop :=
  aad.length < maxAeadAadLen ∧ pt.length ≤ maxAeadPtLen

/-- **Theorem (`chacha20_counter_no_wrap_rfc8439`)**:
Under `ptLen ≤ maxAeadPtLen = (2^32 - 1) * 64`, EVERY data block index `i < (ptLen + 63) / 64`
has 32-bit ChaCha20 block counter `ctr = 1 + i` strictly in `[1, 2^32 - 1]`, so
`(1 + i) % mask32 ≠ 0` (Block 0 Poly1305 OTK is NEVER reused as a data keystream block). -/
theorem chacha20_counter_no_wrap_rfc8439 (ptLen : Nat) (hLen : ptLen ≤ maxAeadPtLen) :
    ∀ i : Nat, i < (ptLen + 63) / 64 →
      1 ≤ 1 + i ∧ 1 + i < mask32 ∧ (1 + i) % mask32 = 1 + i ∧ (1 + i) % mask32 ≠ 0 := by
  intro i hi
  have hmax : maxAeadPtLen = (2 ^ 32 - 1) * 64 := rfl
  have hm32 : mask32 = 2 ^ 32 := rfl
  have hlt : 1 + i < mask32 := by omega
  have hmod : (1 + i) % mask32 = 1 + i := Nat.mod_eq_of_lt hlt
  exact ⟨by omega, hlt, hmod, by omega⟩

/-- **Tight Negative Control (`neg_chacha20_counter_wraps_to_otk_at_max_plus_1`)**:
At `ptLen = maxAeadPtLen + 1`, the final data block index `i = 2^32 - 1` satisfies
`i < (ptLen + 63) / 64` yet its 32-bit counter `(1 + i) % mask32 = 0`, colliding directly
with Block 0 (the Poly1305 OTK)! -/
theorem neg_chacha20_counter_wraps_to_otk_at_max_plus_1 :
    let ptLen := maxAeadPtLen + 1
    let i := 2 ^ 32 - 1
    i < (ptLen + 63) / 64 ∧ (1 + i) % mask32 = 0 := by
  refine ⟨?_, ?_⟩
  · unfold maxAeadPtLen; omega
  · unfold mask32; decide

def pad16 (xs : List Nat) : List Nat :=
  List.replicate ((16 - (xs.length % 16)) % 16) 0

def aeadMacData (aad ct : List Nat) : List Nat :=
  aad ++ pad16 aad ++ ct ++ pad16 ct ++ writeLe64 aad.length ++ writeLe64 ct.length

def aeadPoly1305Otk (key nonce : List Nat) : List Nat :=
  (chacha20Block key 0 nonce).take 32

def aeadTag (key nonce aad ct : List Nat) : List Nat :=
  poly1305Mac (aeadPoly1305Otk key nonce) (aeadMacData aad ct)

/-- Low-level RFC 8439 §2.8 AEAD_CHACHA20_POLY1305 Seal -> `(ciphertext, tag)`.
Callers MUST enforce `Rfc8439AeadLenOk aad pt` (`pt.length ≤ maxAeadPtLen`, `aad.length < 2^64`)
or use `aeadSealChecked` so the 32-bit ChaCha20 block counter never wraps to Block 0 (OTK reuse). -/
def aeadSeal (key nonce aad pt : List Nat) : List Nat × List Nat :=
  let ct := chacha20Xor key 1 nonce pt
  let tag := aeadTag key nonce aad ct
  (ct, tag)

/-- Fail-closed RFC 8439 §2.4/§2.8 AEAD Seal rejecting any input exceeding `maxAeadPtLen`
(`(2^32 - 1) * 64`) or `maxAeadAadLen` (`2^64`). -/
def aeadSealChecked (key nonce aad pt : List Nat) : Option (List Nat × List Nat) :=
  if decide (aad.length < maxAeadAadLen) && decide (pt.length ≤ maxAeadPtLen) then
    some (aeadSeal key nonce aad pt)
  else
    none

/-- AEAD Open result: `.ok plaintext` or fail-closed `.err zeroedOut`. -/
inductive AeadOpenResult where
  | ok (pt : List Nat)
  | err (zeroedOut : List Nat)
  deriving DecidableEq, Repr

/-- Low-level RFC 8439 §2.8 AEAD_CHACHA20_POLY1305 Open (verify-then-decrypt; zero output on reject).
Callers MUST enforce `Rfc8439AeadLenOk aad ct` or use `aeadOpenChecked`. -/
def aeadOpen (key nonce aad ct tag : List Nat) : AeadOpenResult :=
  let expected := aeadTag key nonce aad ct
  if ctTagEq expected tag then
    .ok (chacha20Xor key 1 nonce ct)
  else
    .err (List.replicate ct.length 0)

/-- Fail-closed RFC 8439 §2.4/§2.8 AEAD Open rejecting any input exceeding `maxAeadPtLen`
(`(2^32 - 1) * 64`) or `maxAeadAadLen` (`2^64`) with a zeroed output buffer. -/
def aeadOpenChecked (key nonce aad ct tag : List Nat) : AeadOpenResult :=
  if decide (aad.length < maxAeadAadLen) && decide (ct.length ≤ maxAeadPtLen) then
    aeadOpen key nonce aad ct tag
  else
    .err (List.replicate ct.length 0)

/-- **Theorem (`aead_roundtrip`)**:
Sealing any valid byte plaintext and opening with the same `(key, nonce, aad)` always
recovers the exact plaintext. -/
theorem aead_roundtrip (key nonce aad pt : List Nat) (hbytes : ∀ b ∈ pt, b < 256) :
    let res := aeadSeal key nonce aad pt
    aeadOpen key nonce aad res.1 res.2 = .ok pt := by
  dsimp only [aeadSeal, aeadOpen]
  have heq : ctTagEq (aeadTag key nonce aad (chacha20Xor key 1 nonce pt))
      (aeadTag key nonce aad (chacha20Xor key 1 nonce pt)) = true :=
    (ctTagEq_iff_eq _ _).mpr rfl
  rw [heq]
  simp only [↓reduceIte, AeadOpenResult.ok.injEq]
  exact chacha20Xor_involution key 1 nonce pt hbytes

/-- **Theorem (`aead_checked_roundtrip`)**:
Under `Rfc8439AeadLenOk aad pt` (`aad.length < 2^64 ∧ pt.length ≤ (2^32 - 1) * 64`),
`aeadSealChecked` succeeds and `aeadOpenChecked` recovers `pt` verbatim with zero counter wrap. -/
theorem aead_checked_roundtrip (key nonce aad pt : List Nat)
    (hlen : Rfc8439AeadLenOk aad pt) (hbytes : ∀ b ∈ pt, b < 256) :
    ∃ ct tag,
      aeadSealChecked key nonce aad pt = some (ct, tag) ∧
      aeadOpenChecked key nonce aad ct tag = .ok pt := by
  rcases hlen with ⟨haad, hpt⟩
  refine ⟨(aeadSeal key nonce aad pt).1, (aeadSeal key nonce aad pt).2, ?_, ?_⟩
  · unfold aeadSealChecked
    simp [haad, hpt]
  · unfold aeadOpenChecked
    have hctLen : (aeadSeal key nonce aad pt).1.length ≤ maxAeadPtLen := by
      unfold aeadSeal; dsimp only; rw [chacha20Xor_len]; exact hpt
    simp only [haad, hctLen, decide_true, Bool.and_self, ↓reduceIte]
    exact aead_roundtrip key nonce aad pt hbytes

/-- **Theorem (`aead_checked_rejects_oversize_pt`)**:
Any plaintext strictly exceeding `maxAeadPtLen = (2^32 - 1) * 64` is rejected fail-closed
by `aeadSealChecked` (`= none`), making Block-0 OTK counter wrap unrepresentable. -/
theorem aead_checked_rejects_oversize_pt (key nonce aad pt : List Nat)
    (hover : maxAeadPtLen < pt.length) :
    aeadSealChecked key nonce aad pt = none := by
  unfold aeadSealChecked
  have hnot : ¬ (pt.length ≤ maxAeadPtLen) := by omega
  simp [hnot]

/-- **Theorem (`aead_checked_open_rejects_oversize_ct`)**:
Any ciphertext strictly exceeding `maxAeadPtLen = (2^32 - 1) * 64` is rejected fail-closed
by `aeadOpenChecked` with an all-zero output buffer. -/
theorem aead_checked_open_rejects_oversize_ct (key nonce aad ct tag : List Nat)
    (hover : maxAeadPtLen < ct.length) :
    aeadOpenChecked key nonce aad ct tag = .err (List.replicate ct.length 0) := by
  unfold aeadOpenChecked
  have hnot : ¬ (ct.length ≤ maxAeadPtLen) := by omega
  simp [hnot]

/-- **Theorem (`aead_tag_tamper_fails_closed`)**:
Any modification to the authentication tag is rejected with a zeroed output buffer. -/
theorem aead_tag_tamper_fails_closed (key nonce aad pt tag' : List Nat)
    (htamper : tag' ≠ (aeadSeal key nonce aad pt).2) :
    aeadOpen key nonce aad (aeadSeal key nonce aad pt).1 tag' =
      .err (List.replicate pt.length 0) := by
  dsimp only [aeadSeal, aeadOpen] at htamper ⊢
  have hne : ctTagEq (aeadTag key nonce aad (chacha20Xor key 1 nonce pt)) tag' = false := by
    cases h : ctTagEq (aeadTag key nonce aad (chacha20Xor key 1 nonce pt)) tag'
    · rfl
    · exact absurd ((ctTagEq_iff_eq _ _).mp h).symm htamper
  rw [hne]
  simp [chacha20Xor_len]

/-- **Theorem (`aead_open_reject_zero_output`)**:
Whenever `aeadOpen` rejects, the returned output buffer has length `ct.length` and every
byte is strictly `0` (zero plaintext leakage). -/
theorem aead_open_reject_zero_output (key nonce aad ct tag out : List Nat)
    (hrej : aeadOpen key nonce aad ct tag = .err out) :
    out.length = ct.length ∧ ∀ b ∈ out, b = 0 := by
  dsimp only [aeadOpen] at hrej
  split at hrej
  · cases hrej
  · injection hrej with hout
    subst hout
    exact ⟨List.length_replicate, fun b hb => List.eq_of_mem_replicate hb⟩

/-! ============================================================================
    SECTION 3B: Official IETF RFC 8439 Test Vector Proofs (§2.3.2, §2.5.2, §2.8.2)
    ============================================================================ -/

def rfc232Key : List Nat :=
  [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
   0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
   0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17,
   0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f]

def rfc232Nonce : List Nat :=
  [0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00]

def rfc232ExpectedBlock : List Nat :=
  [0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15,
   0x50, 0x0f, 0xdd, 0x1f, 0xa3, 0x20, 0x71, 0xc4,
   0xc7, 0xd1, 0xf4, 0xc7, 0x33, 0xc0, 0x68, 0x03,
   0x04, 0x22, 0xaa, 0x9a, 0xc3, 0xd4, 0x6c, 0x4e,
   0xd2, 0x82, 0x64, 0x46, 0x07, 0x9f, 0xaa, 0x09,
   0x14, 0xc2, 0xd7, 0x05, 0xd9, 0x8b, 0x02, 0xa2,
   0xb5, 0x12, 0x9c, 0xd1, 0xde, 0x16, 0x4e, 0xb9,
   0xcb, 0xd0, 0x83, 0xe8, 0xa2, 0x50, 0x3c, 0x4e]

/-- **Theorem (`rfc8439_2_3_2_chacha20_block_vector`)**:
Kernel-verified exact match on all 64 bytes of IETF RFC 8439 §2.3.2. -/
theorem rfc8439_2_3_2_chacha20_block_vector :
    chacha20Block rfc232Key 1 rfc232Nonce = rfc232ExpectedBlock := rfl

def rfc252Key : List Nat :=
  [0x85, 0xd6, 0xbe, 0x78, 0x57, 0x55, 0x6d, 0x33,
   0x7f, 0x44, 0x52, 0xfe, 0x42, 0xd5, 0x06, 0xa8,
   0x01, 0x03, 0x80, 0x8a, 0xfb, 0x0d, 0xb2, 0xfd,
   0x4a, 0xbf, 0xf6, 0xaf, 0x41, 0x49, 0xf5, 0x1b]

def rfc252Msg : List Nat :=
  [0x43, 0x72, 0x79, 0x70, 0x74, 0x6f, 0x67, 0x72,
   0x61, 0x70, 0x68, 0x69, 0x63, 0x20, 0x46, 0x6f,
   0x72, 0x75, 0x6d, 0x20, 0x52, 0x65, 0x73, 0x65,
   0x61, 0x72, 0x63, 0x68, 0x20, 0x47, 0x72, 0x6f,
   0x75, 0x70]

def rfc252ExpectedTag : List Nat :=
  [0xa8, 0x06, 0x1d, 0xc1, 0x30, 0x51, 0x36, 0xc6,
   0xc2, 0x2b, 0x8b, 0xaf, 0x0c, 0x01, 0x27, 0xa9]

/-- **Theorem (`rfc8439_2_5_2_poly1305_mac_vector`)**:
Kernel-verified exact match on all 16 tag bytes of IETF RFC 8439 §2.5.2. -/
theorem rfc8439_2_5_2_poly1305_mac_vector :
    poly1305Mac rfc252Key rfc252Msg = rfc252ExpectedTag := rfl

def rfc282Key : List Nat :=
  [0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87,
   0x88, 0x89, 0x8a, 0x8b, 0x8c, 0x8d, 0x8e, 0x8f,
   0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97,
   0x98, 0x99, 0x9a, 0x9b, 0x9c, 0x9d, 0x9e, 0x9f]

def rfc282Nonce : List Nat :=
  [0x07, 0x00, 0x00, 0x00, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47]

def rfc282Aad : List Nat :=
  [0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7]

def rfc282ExpectedOtk : List Nat :=
  [0x7b, 0xac, 0x2b, 0x25, 0x2d, 0xb4, 0x47, 0xaf,
   0x09, 0xb6, 0x7a, 0x55, 0xa4, 0xe9, 0x55, 0x84,
   0x0a, 0xe1, 0xd6, 0x73, 0x10, 0x75, 0xd9, 0xeb,
   0x2a, 0x93, 0x75, 0x78, 0x3e, 0xd5, 0x53, 0xff]

/-- **Theorem (`rfc8439_2_8_2_otk_vector`)**:
Kernel-verified exact match on the 32-byte RFC 8439 §2.8.2 Poly1305 one-time key. -/
theorem rfc8439_2_8_2_otk_vector :
    aeadPoly1305Otk rfc282Key rfc282Nonce = rfc282ExpectedOtk := rfl

def rfc282SamplePt : List Nat :=
  [0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd, 0xef,
   0xfe, 0xdc, 0xba, 0x98, 0x76, 0x54, 0x32, 0x10,
   0x42, 0x43, 0x44, 0x45]

/-- **Theorem (`rfc8439_2_8_2_aead_seal_open_tamper`)**:
Concrete RFC 8439 §2.8.2 key/nonce/AAD AEAD seal, valid open, and 1-bit CT/AAD/tag
tamper fail-closed rejection with zeroed output. -/
theorem rfc8439_2_8_2_aead_seal_open_tamper :
    let sealed := aeadSeal rfc282Key rfc282Nonce rfc282Aad rfc282SamplePt
    let tamperedCt := match sealed.1 with | b :: bs => (b ^^^ 1) :: bs | [] => []
    let tamperedAad := match rfc282Aad with | b :: bs => (b ^^^ 1) :: bs | [] => []
    let tamperedTag := match sealed.2 with | b :: bs => (b ^^^ 1) :: bs | [] => []
    aeadOpen rfc282Key rfc282Nonce rfc282Aad sealed.1 sealed.2 = .ok rfc282SamplePt ∧
    aeadOpen rfc282Key rfc282Nonce rfc282Aad tamperedCt sealed.2 = .err (List.replicate 20 0) ∧
    aeadOpen rfc282Key rfc282Nonce tamperedAad sealed.1 sealed.2 = .err (List.replicate 20 0) ∧
    aeadOpen rfc282Key rfc282Nonce rfc282Aad sealed.1 tamperedTag = .err (List.replicate 20 0) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ============================================================================
    SECTION 4: Zero-Gap `X86_64StoreWorldSem` Machine-Bytes Certification
               for `kernels/crypto/rfc8439_ct_verify.nssa` (436 B, 136 B stack)
    ============================================================================ -/

/-- Exact `StoreWorldProg` AST of `kernels/crypto/rfc8439_ct_verify.nssa`
(16 slots, 128 B frame, 136 B static stack, 0 callees). -/
def rfc8439CtVerifyProg : StoreWorldProg where
  numSlots := 16
  frameBytes := 128
  retSlot := 15
  body :=
    .pair
      (.pair
        (.pair
          (.pair (.setConst 4 0#64) (.setConst 5 8#64))
          (.pair (.setConst 6 16#64) (.setConst 7 24#64)))
        (.pair
          (.pair (.load .ram .u64 8 0 4) (.load .ram .u64 9 0 5))
          (.pair (.load .ram .u64 10 0 6) (.load .ram .u64 11 0 7))))
      (.pair
        (.pair
          (.pair (.binOp .bxor 12 8 10) (.binOp .bxor 13 9 11))
          (.pair (.binOp .bor 14 12 13) (.setConst 15 0#64)))
        (.ifNz 14
          (.pair
            (.store .ram .u64 1 4 4)
            (.pair
              (.store .ram .u64 1 5 4)
              (.setConst 15 (0xffffffffffffffdf#64))))
          .nop))

/-- Exact 436-byte x86-64 machine code emitted by `noble-lower compile-store-world`
for `kernels/crypto/rfc8439_ct_verify.nssa` (`ssa_blake3 = 9d146e19...`). -/
def rfc8439CtVerifyChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0x80, 0x00, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24],
  [0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x48],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x4f, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0xb8, 0xdf, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x80, 0x00, 0x00, 0x00, 0x5b, 0xc3]
]

def rfc8439CtVerifyEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 64), (1, 64)]
  hasWorldToken := true

theorem rfc8439CtVerifyProg_validated :
    validateStoreWorldLinked rfc8439CtVerifyProg [] rfc8439CtVerifyChunks rfc8439CtVerifyChunks = true := rfl

theorem rfc8439CtVerifyProg_safe :
    checkStoreWorldSafe rfc8439CtVerifyProg [] rfc8439CtVerifyEntryPre = true := rfl

theorem rfc8439CtVerifyProg_static_stack_bound :
    swStaticStackBound rfc8439CtVerifyProg [] = 136 := rfl

private theorem bv64_or_xor_eq_zero_iff (a b c d : BitVec 64) :
    ((a ^^^ b) ||| (c ^^^ d)) = 0#64 ↔ a = b ∧ c = d := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h'
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at h' ⊢
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h'
      cases hc : c.getLsbD i <;> cases hd : d.getLsbD i <;> simp [hc, hd] at h' ⊢
  · rintro ⟨rfl, rfl⟩
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp

private theorem evalSW_pair (lt : List LinkEntry) (s1 s2 : StoreWorldStmt) (env : SlotEnv) (w : World)
    {env1 : SlotEnv} {w1 : World} {res : SlotEnv × World}
    (h1 : evalStoreWorldStmt lt s1 env w = (env1, w1))
    (h2 : evalStoreWorldStmt lt s2 env1 w1 = res) :
    evalStoreWorldStmt lt (.pair s1 s2) env w = res := by
  change (let (e', w') := evalStoreWorldStmt lt s1 env w; evalStoreWorldStmt lt s2 e' w') = res
  rw [h1]; exact h2

private theorem rfc8439CtVerifyProg_ast_exact (tags out op arg : BitVec 64) (mem : Mem) :
    let compLo := readU64 mem tags
    let compHi := readU64 mem (tags + 8#64)
    let expLo  := readU64 mem (tags + 16#64)
    let expHi  := readU64 mem (tags + 24#64)
    let diff   := (compLo ^^^ expLo) ||| (compHi ^^^ expHi)
    evalStoreWorldProg rfc8439CtVerifyProg [] tags out op arg mem =
      if diff != 0#64 then
        ((-33#64 : BitVec 64), writeU64 (writeU64 mem out 0#64) (out + 8#64) 0#64)
      else
        (0#64, mem) := by
  dsimp only
  let compLo := readU64 mem tags
  let compHi := readU64 mem (tags + 8#64)
  let expLo  := readU64 mem (tags + 16#64)
  let expHi  := readU64 mem (tags + 24#64)
  let diff   := (compLo ^^^ expLo) ||| (compHi ^^^ expHi)
  let e0  := initSlotEnv tags out op arg
  let e1  := updateSlot e0 4 0#64
  let e2  := updateSlot e1 5 8#64
  let e3  := updateSlot e2 6 16#64
  let e4  := updateSlot e3 7 24#64
  let e5  := updateSlot e4 8 compLo
  let e6  := updateSlot e5 9 compHi
  let e7  := updateSlot e6 10 expLo
  let e8  := updateSlot e7 11 expHi
  let e9  := updateSlot e8 12 (compLo ^^^ expLo)
  let e10 := updateSlot e9 13 (compHi ^^^ expHi)
  let e11 := updateSlot e10 14 diff
  let e12 := updateSlot e11 15 0#64
  let w0 : World := { mem := mem }
  have h1 : evalStoreWorldStmt []
      (.pair (.pair (.setConst 4 0#64) (.setConst 5 8#64))
             (.pair (.setConst 6 16#64) (.setConst 7 24#64))) e0 w0 = (e4, w0) := rfl
  have h2 : evalStoreWorldStmt []
      (.pair (.pair (.load .ram .u64 8 0 4) (.load .ram .u64 9 0 5))
             (.pair (.load .ram .u64 10 0 6) (.load .ram .u64 11 0 7))) e4 w0 = (e8, w0) := by
    have hadd0 : tags + 0#64 = tags := BitVec.add_zero tags
    change (updateSlot (updateSlot (updateSlot (updateSlot e4 8 (readU64 mem (tags + 0#64)))
            9 (readU64 mem (tags + 8#64))) 10 (readU64 mem (tags + 16#64))) 11 (readU64 mem (tags + 24#64)), w0)
           = (e8, w0)
    rw [hadd0]
  have h3 : evalStoreWorldStmt []
      (.pair (.pair (.binOp .bxor 12 8 10) (.binOp .bxor 13 9 11))
             (.pair (.binOp .bor 14 12 13) (.setConst 15 0#64))) e8 w0 = (e12, w0) := rfl
  have h4 : evalStoreWorldStmt []
      (.ifNz 14
        (.pair (.store .ram .u64 1 4 4)
               (.pair (.store .ram .u64 1 5 4) (.setConst 15 (0xffffffffffffffdf#64))))
        .nop) e12 w0 =
      if diff != 0#64 then
        (updateSlot e12 15 (0xffffffffffffffdf#64),
          { w0 with mem := writeU64 (writeU64 mem out 0#64) (out + 8#64) 0#64 })
      else
        (e12, w0) := by
    have hadd0 : out + 0#64 = out := BitVec.add_zero out
    change (if diff != 0#64 then
              (updateSlot e12 15 (0xffffffffffffffdf#64),
                { w0 with mem := writeU64 (writeU64 mem (out + 0#64) 0#64) (out + 8#64) 0#64 })
            else (e12, w0)) = _
    rw [hadd0]
  have hbody : evalStoreWorldStmt [] rfc8439CtVerifyProg.body e0 w0 =
      if diff != 0#64 then
        (updateSlot e12 15 (0xffffffffffffffdf#64),
          { w0 with mem := writeU64 (writeU64 mem out 0#64) (out + 8#64) 0#64 })
      else
        (e12, w0) :=
    evalSW_pair [] _ _ e0 w0 (evalSW_pair [] _ _ e0 w0 h1 h2) (evalSW_pair [] _ _ e8 w0 h3 h4)
  unfold evalStoreWorldProg
  rw [show evalStoreWorldStmt [] rfc8439CtVerifyProg.body (initSlotEnv tags out op arg) { mem := mem } =
        (if diff != 0#64 then
          (updateSlot e12 15 (0xffffffffffffffdf#64),
            { w0 with mem := writeU64 (writeU64 mem out 0#64) (out + 8#64) 0#64 })
        else (e12, w0)) from hbody]
  cases hc : (diff != 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte]; rfl

/-- **Theorem (`rfc8439CtVerify_x86_bytes_sound`)**:
ZERO-GAP End-to-End Machine-Code Certification for `kernels/crypto/rfc8439_ct_verify.nssa`!
Composes `rfc8439CtVerifyProg_validated`, `rfc8439CtVerifyProg_safe`,
`checkStoreWorldSafe_sound`, and `validateStoreWorldLinked_sound` on the actual 436-byte
`noble-lower compile-store-world` x86-64 binary under arbitrary `havoc` and arbitrary
`stackMem0`:
  - Halts within `swStepBound` with full System V AMD64 ABI & `maxStackUsed ≤ 136`
  - Returns `0#64` with zero memory mutation iff the 128-bit tags `(compLo, compHi)` and
    `(expLo, expHi)` are equal
  - Returns `-33#64` and zeroes `out[0..16)` whenever any bit of the 128-bit tag differs! -/
theorem rfc8439CtVerify_x86_bytes_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 136 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat rfc8439CtVerifyEntryPre init writable) :
    let compLo := readU64 init.mem0 init.rdi
    let compHi := readU64 init.mem0 (init.rdi + 8#64)
    let expLo  := readU64 init.mem0 (init.rdi + 16#64)
    let expHi  := readU64 init.mem0 (init.rdi + 24#64)
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked rfc8439CtVerifyChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound rfc8439CtVerifyProg [] init ∧
      post.halted = true ∧
      ((compLo = expLo ∧ compHi = expHi) →
        post.rax = 0#64 ∧ post.mem = init.mem0) ∧
      (¬(compLo = expLo ∧ compHi = expHi) →
        post.rax = (-33#64) ∧
        post.mem = writeU64 (writeU64 init.mem0 init.rsi 0#64) (init.rsi + 8#64) 0#64) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 136 := by
  dsimp only
  intro havoc
  have hsafe := checkStoreWorldSafe_sound rfc8439CtVerifyProg [] rfc8439CtVerifyEntryPre
    rfc8439CtVerifyProg_safe init writable hpre
  have hsound := validateStoreWorldLinked_sound rfc8439CtVerifyProg []
    rfc8439CtVerifyChunks rfc8439CtVerifyChunks
    rfc8439CtVerifyProg_validated (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign
    (by change swStaticStackBound rfc8439CtVerifyProg [] ≤ stackLimit
        rw [rfc8439CtVerifyProg_static_stack_bound]; exact hstack)
    hdisj hsafe havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  dsimp only [List.map] at hsteps hrax hmemPt hstk
  have hmemEq : post.mem =
      (evalStoreWorldProg rfc8439CtVerifyProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  have hast := rfc8439CtVerifyProg_ast_exact init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hast
  rw [rfc8439CtVerifyProg_static_stack_bound] at hstk
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, hframe,
          hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · intro heq
    have hdiff0 : ((readU64 init.mem0 init.rdi ^^^ readU64 init.mem0 (init.rdi + 16#64)) |||
        (readU64 init.mem0 (init.rdi + 8#64) ^^^ readU64 init.mem0 (init.rdi + 24#64))) = 0#64 :=
      (bv64_or_xor_eq_zero_iff _ _ _ _).mpr heq
    rw [hdiff0] at hast
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hast
    rw [hast] at hrax hmemEq
    exact ⟨hrax, hmemEq⟩
  · intro hne
    have hdiffNe : ((readU64 init.mem0 init.rdi ^^^ readU64 init.mem0 (init.rdi + 16#64)) |||
        (readU64 init.mem0 (init.rdi + 8#64) ^^^ readU64 init.mem0 (init.rdi + 24#64))) ≠ 0#64 :=
      fun h0 => hne ((bv64_or_xor_eq_zero_iff _ _ _ _).mp h0)
    have hcond : (((readU64 init.mem0 init.rdi ^^^ readU64 init.mem0 (init.rdi + 16#64)) |||
        (readU64 init.mem0 (init.rdi + 8#64) ^^^ readU64 init.mem0 (init.rdi + 24#64))) != 0#64) = true :=
      bne_iff_ne.mpr hdiffNe
    rw [hcond] at hast
    simp only [↓reduceIte] at hast
    rw [hast] at hrax hmemEq
    exact ⟨hrax, hmemEq⟩

/-- **Theorem (`rfc8439CtVerify_non_vacuous`)**:
Constructive non-vacuity witness showing all preconditions of
`rfc8439CtVerify_x86_bytes_sound` are jointly satisfiable. -/
theorem rfc8439CtVerify_non_vacuous :
    ∃ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (_stackMem0 : Mem),
      init.rsp0.toNat % 16 = 8 ∧
      136 ≤ stackLimit ∧
      StackMemDisjoint init.rsp0 stackLimit init.readable writable ∧
      SWEntryPreSat rfc8439CtVerifyEntryPre init writable := by
  let r0 : MemRange := ⟨0x10000#64, 64⟩
  let r1 : MemRange := ⟨0x20000#64, 64⟩
  let init : MemAbiInitState :=
    { rdi := 0x10000#64, rsi := 0x20000#64, rdx := 0#64, rcx := 0#64
      rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64
      rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64
      zf0 := false, sf0 := false, of0 := false, cf0 := false
      rsp0 := 0x800008#64, retAddr := 0x400000#64
      mem0 := fun _ => 0, readable := [r0, r1] }
  refine ⟨init, [r0, r1], 256, fun _ => 0, by decide, by omega, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro r hr
      simp only [init, r0, r1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · intro r hr
      simp only [r0, r1, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro p hp; simp [rfc8439CtVerifyEntryPre] at hp
    · intro p hp
      simp only [rfc8439CtVerifyEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
      · exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · intro p hp; simp [rfc8439CtVerifyEntryPre] at hp
    · intro t ht; simp [rfc8439CtVerifyEntryPre] at ht
    · intro b hb; simp [rfc8439CtVerifyEntryPre] at hb

end NobleRfc8439Sem
