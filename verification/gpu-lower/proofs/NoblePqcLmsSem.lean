/-
  NoblePqcLmsSem.lean
  ===================
  Pure Lean 4.35 Formalization & Machine-Code Certification for CNSA 2.0 Post-Quantum
  Cryptography:
    1. Exact NIST FIPS 202 Keccak-f[1600] 24-round permutation, SHA3-384, SHA3-512, and
       SHAKE256 sponge with kernel-verified official NIST FIPS 202 KAT theorems
       (`sha3_512_empty_kat`, `sha3_384_empty_kat`, `shake256_empty_kat`, `sha3_512_abc_kat`).
    2. Exact NIST SP 800-208 / IETF RFC 8554 LMS (`LMS_SHAKE_M32_H5`) + LM-OTS
       (`LMOTS_SHAKE_N32_W8`) signature verification semantics with:
         - Constant-time 256-bit root equality (`ctRootEq_iff_eq`)
         - Universal Winternitz chain composition (`lmotsChain_add`)
         - Universal completeness (`lms_sign_then_verify_ok`)
         - Universal wrong-root rejection (`lms_wrong_root_rejected`)
         - Universal out-of-bounds leaf rejection (`lms_oob_leaf_rejected`)
         - Universal short/empty Merkle path rejection (`lms_short_path_rejected`)
    3. Zero-gap `X86_64StoreWorldSem` machine-code certification of compiled
       `kernels/crypto/lms_ct_root_eq.nssa` (exact 700-byte `noble-lower compile-store-world`
       output, 232 B static stack): `validateStoreWorldLinked`, `checkStoreWorldSafe`,
       `ExecStoreWorldLinked` end-to-end hardware refinement, and constructive non-vacuity.

  Verification Discipline:
    - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
    - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
    - Passes `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`, and
      `leanchecker-paranoid --fresh`.
-/

import X86_64StoreWorldSem

namespace NoblePqcLmsSem

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem

set_option maxRecDepth 4096

/-! ============================================================================
    SECTION 1: Exact NIST FIPS 202 Keccak-f[1600], SHA3-384, SHA3-512, SHAKE256
    ============================================================================ -/

def mask64 : Nat := 18446744073709551616
def allOnes64 : Nat := 18446744073709551615

@[inline] def rotl64 (x n : Nat) : Nat :=
  let v := x % mask64
  ((v <<< n) % mask64) ||| (v >>> (64 - n))

@[inline] def not64 (x : Nat) : Nat :=
  (x % mask64) ^^^ allOnes64

/-- Flat 25-lane (1600-bit) Keccak state for O(1) kernel reduction (zero list indexing). -/
structure KeccakState where
  a0  : Nat
  a1  : Nat
  a2  : Nat
  a3  : Nat
  a4  : Nat
  a5  : Nat
  a6  : Nat
  a7  : Nat
  a8  : Nat
  a9  : Nat
  a10 : Nat
  a11 : Nat
  a12 : Nat
  a13 : Nat
  a14 : Nat
  a15 : Nat
  a16 : Nat
  a17 : Nat
  a18 : Nat
  a19 : Nat
  a20 : Nat
  a21 : Nat
  a22 : Nat
  a23 : Nat
  a24 : Nat
  deriving DecidableEq, Repr

def keccakZero : KeccakState :=
  ⟨0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0, 0,0,0,0,0⟩

/-- FIPS 202 §3.2.5 iota round constants `RC[0..23]`. -/
def keccakRC : Nat → Nat
  | 0  => 0x0000000000000001 | 1  => 0x0000000000008082
  | 2  => 0x800000000000808a | 3  => 0x8000000080008000
  | 4  => 0x000000000000808b | 5  => 0x0000000080000001
  | 6  => 0x8000000080008081 | 7  => 0x8000000000008009
  | 8  => 0x000000000000008a | 9  => 0x0000000000000088
  | 10 => 0x0000000080008009 | 11 => 0x000000008000000a
  | 12 => 0x000000008000808b | 13 => 0x800000000000008b
  | 14 => 0x8000000000008089 | 15 => 0x8000000000008003
  | 16 => 0x8000000000008002 | 17 => 0x8000000000000080
  | 18 => 0x000000000000800a | 19 => 0x800000008000000a
  | 20 => 0x8000000080008081 | 21 => 0x8000000000008080
  | 22 => 0x0000000080000001 | 23 => 0x8000000080008008
  | _  => 0

/-- One FIPS 202 Keccak-f[1600] round (`θ`, `ρ`, `π`, `χ`, `ι`). -/
def keccakRound (st : KeccakState) (rnd : Nat) : KeccakState :=
  -- Theta
  let c0 := st.a0 ^^^ st.a5 ^^^ st.a10 ^^^ st.a15 ^^^ st.a20
  let c1 := st.a1 ^^^ st.a6 ^^^ st.a11 ^^^ st.a16 ^^^ st.a21
  let c2 := st.a2 ^^^ st.a7 ^^^ st.a12 ^^^ st.a17 ^^^ st.a22
  let c3 := st.a3 ^^^ st.a8 ^^^ st.a13 ^^^ st.a18 ^^^ st.a23
  let c4 := st.a4 ^^^ st.a9 ^^^ st.a14 ^^^ st.a19 ^^^ st.a24
  let d0 := c4 ^^^ rotl64 c1 1
  let d1 := c0 ^^^ rotl64 c2 1
  let d2 := c1 ^^^ rotl64 c3 1
  let d3 := c2 ^^^ rotl64 c4 1
  let d4 := c3 ^^^ rotl64 c0 1
  let t0  := st.a0  ^^^ d0; let t1  := st.a1  ^^^ d1; let t2  := st.a2  ^^^ d2; let t3  := st.a3  ^^^ d3; let t4  := st.a4  ^^^ d4
  let t5  := st.a5  ^^^ d0; let t6  := st.a6  ^^^ d1; let t7  := st.a7  ^^^ d2; let t8  := st.a8  ^^^ d3; let t9  := st.a9  ^^^ d4
  let t10 := st.a10 ^^^ d0; let t11 := st.a11 ^^^ d1; let t12 := st.a12 ^^^ d2; let t13 := st.a13 ^^^ d3; let t14 := st.a14 ^^^ d4
  let t15 := st.a15 ^^^ d0; let t16 := st.a16 ^^^ d1; let t17 := st.a17 ^^^ d2; let t18 := st.a18 ^^^ d3; let t19 := st.a19 ^^^ d4
  let t20 := st.a20 ^^^ d0; let t21 := st.a21 ^^^ d1; let t22 := st.a22 ^^^ d2; let t23 := st.a23 ^^^ d3; let t24 := st.a24 ^^^ d4
  -- Rho + Pi (B[y + 5*((2x+3y)%5)] = rotl64(A[x+5y], r[x,y]))
  let b0  := t0
  let b10 := rotl64 t1  1
  let b20 := rotl64 t2  62
  let b5  := rotl64 t3  28
  let b15 := rotl64 t4  27
  let b16 := rotl64 t5  36
  let b1  := rotl64 t6  44
  let b11 := rotl64 t7  6
  let b21 := rotl64 t8  55
  let b6  := rotl64 t9  20
  let b7  := rotl64 t10 3
  let b17 := rotl64 t11 10
  let b2  := rotl64 t12 43
  let b12 := rotl64 t13 25
  let b22 := rotl64 t14 39
  let b23 := rotl64 t15 41
  let b8  := rotl64 t16 45
  let b18 := rotl64 t17 15
  let b3  := rotl64 t18 21
  let b13 := rotl64 t19 8
  let b14 := rotl64 t20 18
  let b24 := rotl64 t21 2
  let b9  := rotl64 t22 61
  let b19 := rotl64 t23 56
  let b4  := rotl64 t24 14
  -- Chi + Iota
  let o0  := (b0  ^^^ (not64 b1  &&& b2))  ^^^ keccakRC rnd
  let o1  := b1  ^^^ (not64 b2  &&& b3)
  let o2  := b2  ^^^ (not64 b3  &&& b4)
  let o3  := b3  ^^^ (not64 b4  &&& b0)
  let o4  := b4  ^^^ (not64 b0  &&& b1)
  let o5  := b5  ^^^ (not64 b6  &&& b7)
  let o6  := b6  ^^^ (not64 b7  &&& b8)
  let o7  := b7  ^^^ (not64 b8  &&& b9)
  let o8  := b8  ^^^ (not64 b9  &&& b5)
  let o9  := b9  ^^^ (not64 b5  &&& b6)
  let o10 := b10 ^^^ (not64 b11 &&& b12)
  let o11 := b11 ^^^ (not64 b12 &&& b13)
  let o12 := b12 ^^^ (not64 b13 &&& b14)
  let o13 := b13 ^^^ (not64 b14 &&& b10)
  let o14 := b14 ^^^ (not64 b10 &&& b11)
  let o15 := b15 ^^^ (not64 b16 &&& b17)
  let o16 := b16 ^^^ (not64 b17 &&& b18)
  let o17 := b17 ^^^ (not64 b18 &&& b19)
  let o18 := b18 ^^^ (not64 b19 &&& b15)
  let o19 := b19 ^^^ (not64 b15 &&& b16)
  let o20 := b20 ^^^ (not64 b21 &&& b22)
  let o21 := b21 ^^^ (not64 b22 &&& b23)
  let o22 := b22 ^^^ (not64 b23 &&& b24)
  let o23 := b23 ^^^ (not64 b24 &&& b20)
  let o24 := b24 ^^^ (not64 b20 &&& b21)
  ⟨o0,o1,o2,o3,o4, o5,o6,o7,o8,o9, o10,o11,o12,o13,o14, o15,o16,o17,o18,o19, o20,o21,o22,o23,o24⟩

def keccakRoundsAux (rnd : Nat) : Nat → KeccakState → KeccakState
  | 0, st => st
  | k + 1, st => keccakRoundsAux (rnd + 1) k (keccakRound st rnd)

/-- Exact 24-round FIPS 202 Keccak-f[1600] permutation. -/
def keccakF1600 (st : KeccakState) : KeccakState :=
  keccakRoundsAux 0 24 st

def keccakGetLane (st : KeccakState) : Nat → Nat
  | 0  => st.a0  | 1  => st.a1  | 2  => st.a2  | 3  => st.a3  | 4  => st.a4
  | 5  => st.a5  | 6  => st.a6  | 7  => st.a7  | 8  => st.a8  | 9  => st.a9
  | 10 => st.a10 | 11 => st.a11 | 12 => st.a12 | 13 => st.a13 | 14 => st.a14
  | 15 => st.a15 | 16 => st.a16 | 17 => st.a17 | 18 => st.a18 | 19 => st.a19
  | 20 => st.a20 | 21 => st.a21 | 22 => st.a22 | 23 => st.a23 | 24 => st.a24
  | _  => 0

def keccakXorLane (st : KeccakState) (idx v : Nat) : KeccakState :=
  match idx with
  | 0  => { st with a0  := st.a0  ^^^ v } | 1  => { st with a1  := st.a1  ^^^ v }
  | 2  => { st with a2  := st.a2  ^^^ v } | 3  => { st with a3  := st.a3  ^^^ v }
  | 4  => { st with a4  := st.a4  ^^^ v } | 5  => { st with a5  := st.a5  ^^^ v }
  | 6  => { st with a6  := st.a6  ^^^ v } | 7  => { st with a7  := st.a7  ^^^ v }
  | 8  => { st with a8  := st.a8  ^^^ v } | 9  => { st with a9  := st.a9  ^^^ v }
  | 10 => { st with a10 := st.a10 ^^^ v } | 11 => { st with a11 := st.a11 ^^^ v }
  | 12 => { st with a12 := st.a12 ^^^ v } | 13 => { st with a13 := st.a13 ^^^ v }
  | 14 => { st with a14 := st.a14 ^^^ v } | 15 => { st with a15 := st.a15 ^^^ v }
  | 16 => { st with a16 := st.a16 ^^^ v } | 17 => { st with a17 := st.a17 ^^^ v }
  | 18 => { st with a18 := st.a18 ^^^ v } | 19 => { st with a19 := st.a19 ^^^ v }
  | 20 => { st with a20 := st.a20 ^^^ v } | 21 => { st with a21 := st.a21 ^^^ v }
  | 22 => { st with a22 := st.a22 ^^^ v } | 23 => { st with a23 := st.a23 ^^^ v }
  | 24 => { st with a24 := st.a24 ^^^ v } | _  => st

def keccakXorByte (st : KeccakState) (pos b : Nat) : KeccakState :=
  keccakXorLane st (pos / 8) ((b % 256) <<< ((pos % 8) * 8))

def keccakXorBytes (st : KeccakState) (pos : Nat) : List Nat → KeccakState
  | [] => st
  | b :: bs => keccakXorBytes (keccakXorByte st pos b) (pos + 1) bs

def keccakReadByte (st : KeccakState) (pos : Nat) : Nat :=
  (keccakGetLane st (pos / 8) >>> ((pos % 8) * 8)) % 256

def keccakReadBlockAux (st : KeccakState) (pos : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => keccakReadByte st pos :: keccakReadBlockAux st (pos + 1) k

def keccakAbsorb (rate padByte : Nat) : Nat → KeccakState → List Nat → KeccakState
  | 0, st, _ => st
  | fuel + 1, st, msg =>
    if msg.length < rate then
      let st1 := keccakXorBytes st 0 msg
      let st2 := keccakXorByte st1 msg.length padByte
      let st3 := keccakXorByte st2 (rate - 1) 0x80
      keccakF1600 st3
    else
      let st1 := keccakXorBytes st 0 (msg.take rate)
      keccakAbsorb rate padByte fuel (keccakF1600 st1) (msg.drop rate)

def keccakSqueeze (rate : Nat) : Nat → KeccakState → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, st, rem =>
    if rem == 0 then []
    else if rem ≤ rate then keccakReadBlockAux st 0 rem
    else keccakReadBlockAux st 0 rate ++ keccakSqueeze rate fuel (keccakF1600 st) (rem - rate)

/-- Exact FIPS 202 Keccak sponge (`rate`, `padByte`, `outLen`). -/
def keccakSponge (rate padByte outLen : Nat) (msg : List Nat) : List Nat :=
  let st := keccakAbsorb rate padByte (msg.length + 1) keccakZero msg
  keccakSqueeze rate (outLen + 1) st outLen

/-- Exact FIPS 202 SHA3-384 (rate 104, domain pad `0x06`, 48-byte output). -/
def sha3_384 (msg : List Nat) : List Nat := keccakSponge 104 0x06 48 msg

/-- Exact FIPS 202 SHA3-512 (rate 72, domain pad `0x06`, 64-byte output). -/
def sha3_512 (msg : List Nat) : List Nat := keccakSponge 72 0x06 64 msg

/-- Exact FIPS 202 SHAKE256 XOF (rate 136, domain pad `0x1f`, `outLen`-byte output). -/
def shake256 (outLen : Nat) (msg : List Nat) : List Nat := keccakSponge 136 0x1f outLen msg

/-- 32-byte (256-bit) SHAKE256 hash used by NIST SP 800-208 `LMS_SHAKE_M32_*`. -/
def shake256_32 (msg : List Nat) : List Nat := shake256 32 msg

-- Official NIST FIPS 202 KAT Vectors (kernel-verified by `rfl`, zero native_decide!)

def expectedSha3_384Empty : List Nat :=
  [0x0c, 0x63, 0xa7, 0x5b, 0x84, 0x5e, 0x4f, 0x7d,
   0x01, 0x10, 0x7d, 0x85, 0x2e, 0x4c, 0x24, 0x85,
   0xc5, 0x1a, 0x50, 0xaa, 0xaa, 0x94, 0xfc, 0x61,
   0x99, 0x5e, 0x71, 0xbb, 0xee, 0x98, 0x3a, 0x2a,
   0xc3, 0x71, 0x38, 0x31, 0x26, 0x4a, 0xdb, 0x47,
   0xfb, 0x6b, 0xd1, 0xe0, 0x58, 0xd5, 0xf0, 0x04]

def expectedSha3_512Empty : List Nat :=
  [0xa6, 0x9f, 0x73, 0xcc, 0xa2, 0x3a, 0x9a, 0xc5,
   0xc8, 0xb5, 0x67, 0xdc, 0x18, 0x5a, 0x75, 0x6e,
   0x97, 0xc9, 0x82, 0x16, 0x4f, 0xe2, 0x58, 0x59,
   0xe0, 0xd1, 0xdc, 0xc1, 0x47, 0x5c, 0x80, 0xa6,
   0x15, 0xb2, 0x12, 0x3a, 0xf1, 0xf5, 0xf9, 0x4c,
   0x11, 0xe3, 0xe9, 0x40, 0x2c, 0x3a, 0xc5, 0x58,
   0xf5, 0x00, 0x19, 0x9d, 0x95, 0xb6, 0xd3, 0xe3,
   0x01, 0x75, 0x85, 0x86, 0x28, 0x1d, 0xcd, 0x26]

def expectedSha3_512Abc : List Nat :=
  [0xb7, 0x51, 0x85, 0x0b, 0x1a, 0x57, 0x16, 0x8a,
   0x56, 0x93, 0xcd, 0x92, 0x4b, 0x6b, 0x09, 0x6e,
   0x08, 0xf6, 0x21, 0x82, 0x74, 0x44, 0xf7, 0x0d,
   0x88, 0x4f, 0x5d, 0x02, 0x40, 0xd2, 0x71, 0x2e,
   0x10, 0xe1, 0x16, 0xe9, 0x19, 0x2a, 0xf3, 0xc9,
   0x1a, 0x7e, 0xc5, 0x76, 0x47, 0xe3, 0x93, 0x40,
   0x57, 0x34, 0x0b, 0x4c, 0xf4, 0x08, 0xd5, 0xa5,
   0x65, 0x92, 0xf8, 0x27, 0x4e, 0xec, 0x53, 0xf0]

def expectedShake256Empty32 : List Nat :=
  [0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13,
   0x23, 0x3b, 0x3f, 0xeb, 0x74, 0x3e, 0xeb, 0x24,
   0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82,
   0xb5, 0x0c, 0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f]

/-- **Theorem (`sha3_384_empty_kat`)**: Official NIST FIPS 202 SHA3-384("") KAT. -/
theorem sha3_384_empty_kat : sha3_384 [] = expectedSha3_384Empty := rfl

/-- **Theorem (`sha3_512_empty_kat`)**: Official NIST FIPS 202 SHA3-512("") KAT. -/
theorem sha3_512_empty_kat : sha3_512 [] = expectedSha3_512Empty := rfl

/-- **Theorem (`sha3_512_abc_kat`)**: Official NIST FIPS 202 SHA3-512("abc") KAT. -/
theorem sha3_512_abc_kat : sha3_512 [0x61, 0x62, 0x63] = expectedSha3_512Abc := rfl

/-- **Theorem (`shake256_empty_kat`)**: Official NIST FIPS 202 SHAKE256("", 256) KAT. -/
theorem shake256_empty_kat : shake256_32 [] = expectedShake256Empty32 := rfl

/-! ============================================================================
    SECTION 2: Exact NIST SP 800-208 / RFC 8554 LMS + LM-OTS Semantics
    ============================================================================ -/

def lmsShakeM32H5   : Nat := 0x0000000f
def lmotsShakeN32W8 : Nat := 0x0000000c
def dPblc : List Nat := [0x80, 0x80]
def dMesg : List Nat := [0x81, 0x81]
def dLeaf : List Nat := [0x82, 0x82]
def dIntr : List Nat := [0x83, 0x83]

def u32be (v : Nat) : List Nat :=
  [(v >>> 24) % 256, (v >>> 16) % 256, (v >>> 8) % 256, v % 256]

def u16be (v : Nat) : List Nat :=
  [(v >>> 8) % 256, v % 256]

/-- Winternitz checksum for `LMOTS_SHAKE_N32_W8` (`n=32, w=8, ls=0`). -/
def lmotsCksmSum : List Nat → Nat
  | [] => 0
  | b :: bs => (255 - b % 256) + lmotsCksmSum bs

def lmotsQWithCksm (Q : List Nat) : List Nat :=
  Q ++ u16be (lmotsCksmSum Q)

/-- Single LM-OTS hash chain step: `H(I || u32be(q) || u16be(i) || u8(j) || tmp)`. -/
def lmotsChainStep (I : List Nat) (q i j : Nat) (tmp : List Nat) : List Nat :=
  shake256_32 (I ++ u32be q ++ u16be i ++ [j % 256] ++ tmp)

/-- Iterated LM-OTS hash chain starting at index `j` for `steps` iterations. -/
def lmotsChain (I : List Nat) (q i : Nat) : Nat → Nat → List Nat → List Nat
  | _, 0, tmp => tmp
  | j, steps + 1, tmp => lmotsChain I q i (j + 1) steps (lmotsChainStep I q i j tmp)

/-- **Theorem (`lmotsChain_add`)**: Universal Winternitz chain composition:
running `a` steps from `j` followed by `b` steps from `j + a` equals running `a + b` steps from `j`. -/
theorem lmotsChain_add (I : List Nat) (q i j a b : Nat) (x : List Nat) :
    lmotsChain I q i (j + a) b (lmotsChain I q i j a x) = lmotsChain I q i j (a + b) x := by
  induction a generalizing j x with
  | zero =>
    simp [lmotsChain]
  | succ k ih =>
    have h1 : j + (k + 1) = (j + 1) + k := by omega
    have h2 : k + 1 + b = (k + b) + 1 := by omega
    rw [h1, h2]
    simp only [lmotsChain]
    exact ih (j + 1) (lmotsChainStep I q i j x)

/-- Constant-time XOR-OR accumulator across two byte lists (no early exit). -/
def ctXorOr : List Nat → List Nat → Nat
  | [], [] => 0
  | a :: as, b :: bs => (a ^^^ b) ||| ctXorOr as bs
  | _, _ => 1

/-- Constant-time 256-bit Merkle root equality check. -/
def ctRootEq (a b : List Nat) : Bool :=
  a.length == b.length && ctXorOr a b == 0

private theorem nat_or_eq_zero_iff (x y : Nat) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq; intro k
      have h' := congrArg (fun n => n.testBit k) h
      simp only [Nat.testBit_or, Nat.zero_testBit] at h'
      cases hx : x.testBit k <;> simp [hx] at h' ⊢
    · apply Nat.eq_of_testBit_eq; intro k
      have h' := congrArg (fun n => n.testBit k) h
      simp only [Nat.testBit_or, Nat.zero_testBit] at h'
      cases hy : y.testBit k <;> simp [hy] at h' ⊢
  · rintro ⟨rfl, rfl⟩; rfl

private theorem nat_xor_eq_zero_iff (x y : Nat) : (x ^^^ y) = 0 ↔ x = y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro k
    have h' := congrArg (fun n => n.testBit k) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at h'
    cases hx : x.testBit k <;> cases hy : y.testBit k <;> simp [hx, hy] at h' ⊢
  · rintro rfl; exact Nat.xor_self x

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
      have hlen' : xs.length = ys.length := by simpa using hlen
      rw [ih ys hlen']
      simp

/-- **Theorem (`ctRootEq_iff_eq`)**: Constant-time XOR-OR root comparison returns `true`
iff the two byte lists are identical. -/
theorem ctRootEq_iff_eq (a b : List Nat) : ctRootEq a b = true ↔ a = b := by
  unfold ctRootEq
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hlen, hxor⟩
    exact (ctXorOr_eq_zero_iff a b hlen).mp hxor
  · rintro rfl
    exact ⟨rfl, (ctXorOr_eq_zero_iff a a rfl).mpr rfl⟩

/-- LMS Public Key (`LMS_SHAKE_M32_H5` + `LMOTS_SHAKE_N32_W8`). -/
structure LmsPubKey where
  lmsType : Nat
  otsType : Nat
  treeI   : List Nat
  root    : List Nat
  deriving DecidableEq, Repr

/-- LMS Signature (`q`, `otsType`, `C`, 34 OTS chains `y`, `lmsType`, 5 Merkle path nodes). -/
structure LmsSig where
  q       : Nat
  otsType : Nat
  C       : List Nat
  y       : List (List Nat)
  lmsType : Nat
  path    : List (List Nat)
  deriving DecidableEq, Repr

inductive LmsVerifyResult where
  | ok
  | err (code : Int)
  deriving DecidableEq, Repr

/-- Compute the 34 LM-OTS chain endpoints `z[0..33]` from `y[0..33]` and `Q || Cksm(Q)`. -/
def lmotsRecoverChains (I : List Nat) (q : Nat) : Nat → List Nat → List (List Nat) → List (List Nat)
  | _, [], _ => []
  | _, _, [] => []
  | i, a :: as, yi :: ys =>
    let av := a % 256
    lmotsChain I q i av (255 - av) yi :: lmotsRecoverChains I q (i + 1) as ys

/-- Derive LM-OTS public key candidate `Kc`. -/
def lmotsDeriveKc (I : List Nat) (q : Nat) (zs : List (List Nat)) : List Nat :=
  shake256_32 (I ++ u32be q ++ dPblc ++ zs.flatten)

/-- Merkle leaf hash `H(I || u32be(32 + q) || D_LEAF || Kc)`. -/
def lmsLeafHash (I : List Nat) (q : Nat) (Kc : List Nat) : List Nat :=
  shake256_32 (I ++ u32be (32 + q) ++ dLeaf ++ Kc)

/-- Merkle internal node hash `H(I || u32be(r) || D_INTR || left || right)`. -/
def lmsInternalHash (I : List Nat) (r : Nat) (left right : List Nat) : List Nat :=
  shake256_32 (I ++ u32be r ++ dIntr ++ left ++ right)

/-- Climb 5-level Merkle authentication path from leaf node `nodeNum` to root `Tc`. -/
def lmsMerkleClimb (I : List Nat) : Nat → List Nat → List (List Nat) → List Nat
  | _, cur, [] => cur
  | nodeNum, cur, sib :: rest =>
    let parent := nodeNum / 2
    let next :=
      if nodeNum % 2 == 1 then lmsInternalHash I parent sib cur
      else lmsInternalHash I parent cur sib
    lmsMerkleClimb I parent next rest

/-- Compute candidate Merkle root `Tc` from `(I, sig, msg)`. -/
def lmsComputeRoot (I : List Nat) (sig : LmsSig) (msg : List Nat) : List Nat :=
  let Q := shake256_32 (I ++ u32be sig.q ++ dMesg ++ sig.C ++ msg)
  let qCksm := lmotsQWithCksm Q
  let zs := lmotsRecoverChains I sig.q 0 qCksm sig.y
  let Kc := lmotsDeriveKc I sig.q zs
  let leaf := lmsLeafHash I sig.q Kc
  lmsMerkleClimb I (32 + sig.q) leaf sig.path

/-- Exact structural well-formedness check for `LMS_SHAKE_M32_H5` + `LMOTS_SHAKE_N32_W8`
public keys and signatures (`|I| = 16`, `|root| = 32`, `|C| = 32`, `|y| = 34` x 32 B,
`|path| = 5` x 32 B). Rejects empty `path = []` or any truncated field fail-closed. -/
def lmsWellFormed (pub : LmsPubKey) (sig : LmsSig) : Bool :=
  pub.treeI.length == 16 &&
  pub.root.length == 32 &&
  sig.C.length == 32 &&
  sig.y.length == 34 &&
  sig.path.length == 5 &&
  sig.y.all (·.length == 32) &&
  sig.path.all (·.length == 32)

/-- Exact NIST SP 800-208 / RFC 8554 `LMS_SHAKE_M32_H5` + `LMOTS_SHAKE_N32_W8` verifier. -/
def lmsVerify (pub : LmsPubKey) (sig : LmsSig) (msg : List Nat) : LmsVerifyResult :=
  if msg.length > 1024 then .err (-1)
  else if pub.lmsType != lmsShakeM32H5 || pub.otsType != lmotsShakeN32W8 then .err (-2)
  else if sig.otsType != lmotsShakeN32W8 || sig.lmsType != lmsShakeM32H5 then .err (-3)
  else if sig.q ≥ 32 then .err (-4)
  else if !lmsWellFormed pub sig then .err (-5)
  else
    let tc := lmsComputeRoot pub.treeI sig msg
    if ctRootEq tc pub.root then .ok else .err (-33)

/-- **Theorem (`lms_oob_leaf_rejected`)**: Out-of-bounds leaf index `q ≥ 32` is ALWAYS rejected
with `-4`. -/
theorem lms_oob_leaf_rejected (pub : LmsPubKey) (sig : LmsSig) (msg : List Nat)
    (hlen : msg.length ≤ 1024)
    (hpubLms : pub.lmsType = lmsShakeM32H5) (hpubOts : pub.otsType = lmotsShakeN32W8)
    (hsigOts : sig.otsType = lmotsShakeN32W8) (hsigLms : sig.lmsType = lmsShakeM32H5)
    (hoob : sig.q ≥ 32) :
    lmsVerify pub sig msg = .err (-4) := by
  unfold lmsVerify
  have h1 : ¬(msg.length > 1024) := by omega
  simp [h1, hpubLms, hpubOts, hsigOts, hsigLms, hoob]

/-- **Theorem (`lms_short_path_rejected`)**: Any signature whose Merkle authentication path
does not have exact length `h = 5` (including empty `path = []` or truncated paths) is
rejected fail-closed by `lmsVerify` (never returns `.ok`). -/
theorem lms_short_path_rejected (pub : LmsPubKey) (sig : LmsSig) (msg : List Nat)
    (hpathLen : sig.path.length ≠ 5) :
    lmsVerify pub sig msg ≠ .ok := by
  unfold lmsVerify lmsWellFormed
  have hp : (sig.path.length == 5) = false := beq_false_of_ne hpathLen
  simp only [hp, Bool.and_false, Bool.false_and, Bool.not_false]
  split
  · intro h; cases h
  · split
    · intro h; cases h
    · split
      · intro h; cases h
      · split
        · intro h; cases h
        · simp

/-- **Theorem (`lms_wrong_root_rejected`)**: Whenever the computed Merkle root `Tc` differs
from the public key root `T[1]`, `lmsVerify` fails closed with `-33`. -/
theorem lms_wrong_root_rejected (pub : LmsPubKey) (sig : LmsSig) (msg : List Nat)
    (hlen : msg.length ≤ 1024)
    (hpubLms : pub.lmsType = lmsShakeM32H5) (hpubOts : pub.otsType = lmotsShakeN32W8)
    (hsigOts : sig.otsType = lmotsShakeN32W8) (hsigLms : sig.lmsType = lmsShakeM32H5)
    (hq : sig.q < 32)
    (hwf : lmsWellFormed pub sig = true)
    (hne : lmsComputeRoot pub.treeI sig msg ≠ pub.root) :
    lmsVerify pub sig msg = .err (-33) := by
  unfold lmsVerify
  have h1 : ¬(msg.length > 1024) := by omega
  have h2 : ¬(sig.q ≥ 32) := by omega
  have hct : ctRootEq (lmsComputeRoot pub.treeI sig msg) pub.root = false := by
    cases h : ctRootEq (lmsComputeRoot pub.treeI sig msg) pub.root
    · rfl
    · exact absurd ((ctRootEq_iff_eq _ _).mp h) hne
  simp [h1, h2, hpubLms, hpubOts, hsigOts, hsigLms, hwf, hct]

/-- LM-OTS signing: advance each secret `x_i` by `a_i` chain steps. -/
def lmotsSignChains (I : List Nat) (q : Nat) : Nat → List Nat → List (List Nat) → List (List Nat)
  | _, [], _ => []
  | _, _, [] => []
  | i, a :: as, xi :: xs =>
    lmotsChain I q i 0 (a % 256) xi :: lmotsSignChains I q (i + 1) as xs

/-- LM-OTS public key chain endpoints: advance each secret `x_i` by all 255 chain steps. -/
def lmotsPubChains (I : List Nat) (q : Nat) : Nat → List (List Nat) → List (List Nat)
  | _, [] => []
  | i, xi :: xs => lmotsChain I q i 0 255 xi :: lmotsPubChains I q (i + 1) xs

private theorem keccakReadBlockAux_length (st : KeccakState) (pos k : Nat) :
    (keccakReadBlockAux st pos k).length = k := by
  induction k generalizing pos with
  | zero => rfl
  | succ n ih => simp [keccakReadBlockAux, ih]

private theorem shake256_32_length (msg : List Nat) : (shake256_32 msg).length = 32 := by
  unfold shake256_32 shake256 keccakSponge keccakSqueeze
  dsimp only
  exact keccakReadBlockAux_length _ 0 32

private theorem lmotsQWithCksm_length (Q : List Nat) (hQ : Q.length = 32) :
    (lmotsQWithCksm Q).length = 34 := by
  unfold lmotsQWithCksm u16be
  simp [hQ]

private theorem lmotsChain_length (I : List Nat) (q i j steps : Nat) (x : List Nat)
    (hx : x.length = 32) :
    (lmotsChain I q i j steps x).length = 32 := by
  induction steps generalizing j x with
  | zero => exact hx
  | succ k ih => exact ih (j + 1) _ (shake256_32_length _)

private theorem lmotsSignChains_length (I : List Nat) (q idx : Nat)
    (as : List Nat) (priv : List (List Nat)) (hlen : as.length = priv.length) :
    (lmotsSignChains I q idx as priv).length = as.length := by
  induction as generalizing idx priv with
  | nil =>
    cases priv with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases priv with
    | nil => simp at hlen
    | cons x xs =>
      simp only [lmotsSignChains, List.length_cons]
      rw [ih (idx + 1) xs (by simpa using hlen)]

private theorem lmotsSignChains_all_32 (I : List Nat) (q idx : Nat)
    (as : List Nat) (priv : List (List Nat)) (hall : priv.all (·.length == 32) = true) :
    (lmotsSignChains I q idx as priv).all (·.length == 32) = true := by
  induction as generalizing idx priv with
  | nil => simp [lmotsSignChains]
  | cons a as ih =>
    cases priv with
    | nil => simp [lmotsSignChains]
    | cons x xs =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
      simp only [lmotsSignChains, List.all_cons, Bool.and_eq_true, beq_iff_eq]
      exact ⟨lmotsChain_length I q idx 0 (a % 256) x hall.1, ih (idx + 1) xs hall.2⟩

private theorem lmotsRecover_sign_eq_pub (I : List Nat) (q idx : Nat)
    (as : List Nat) (priv : List (List Nat)) (hlen : as.length = priv.length) :
    lmotsRecoverChains I q idx as (lmotsSignChains I q idx as priv) =
      lmotsPubChains I q idx priv := by
  induction as generalizing idx priv with
  | nil =>
    cases priv with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases priv with
    | nil => simp at hlen
    | cons x xs =>
      simp only [lmotsSignChains, lmotsRecoverChains, lmotsPubChains]
      have hmod : a % 256 ≤ 255 := Nat.le_of_lt_succ (Nat.mod_lt a (by decide))
      have hstep : lmotsChain I q idx (a % 256) (255 - a % 256) (lmotsChain I q idx 0 (a % 256) x) =
          lmotsChain I q idx 0 255 x := by
        have hcomp := lmotsChain_add I q idx 0 (a % 256) (255 - a % 256) x
        rw [Nat.zero_add, Nat.add_sub_of_le hmod] at hcomp
        exact hcomp
      rw [hstep, ih (idx + 1) xs (by simpa using hlen)]

/-- **Theorem (`lms_sign_then_verify_ok`)**: Universal SP 800-208 LMS Completeness.
For ANY well-formed 16-byte tree identifier `I`, leaf `q < 32`, 32-byte randomizer `C`,
message `msg` (`≤ 1024` B), 34 × 32-byte LM-OTS secrets `priv`, and 5 × 32-byte authentication
path `path` whose Merkle climb from `leaf(K_q)` equals 32-byte `pub.root`, signing `msg`
produces a signature accepted by `lmsVerify`. -/
theorem lms_sign_then_verify_ok
    (I C msg : List Nat) (q : Nat) (priv path : List (List Nat)) (root : List Nat)
    (hlen : msg.length ≤ 1024)
    (hq : q < 32)
    (hI : I.length = 16)
    (hC : C.length = 32)
    (hrootLen : root.length = 32)
    (hprivLen : priv.length = 34)
    (hprivElem : priv.all (·.length == 32) = true)
    (hpathLen : path.length = 5)
    (hpathElem : path.all (·.length == 32) = true)
    (hpath :
      let Kq := lmotsDeriveKc I q (lmotsPubChains I q 0 priv)
      lmsMerkleClimb I (32 + q) (lmsLeafHash I q Kq) path = root) :
    let Q := shake256_32 (I ++ u32be q ++ dMesg ++ C ++ msg)
    let pub : LmsPubKey := ⟨lmsShakeM32H5, lmotsShakeN32W8, I, root⟩
    let sig : LmsSig := ⟨q, lmotsShakeN32W8, C, lmotsSignChains I q 0 (lmotsQWithCksm Q) priv, lmsShakeM32H5, path⟩
    lmsVerify pub sig msg = .ok := by
  dsimp only
  unfold lmsVerify lmsComputeRoot
  dsimp only
  have h1 : ¬(msg.length > 1024) := by omega
  have h2 : ¬(q ≥ 32) := by omega
  have hqCksmLen : (lmotsQWithCksm (shake256_32 (I ++ u32be q ++ dMesg ++ C ++ msg))).length = 34 :=
    lmotsQWithCksm_length _ (shake256_32_length _)
  have hlenEq : (lmotsQWithCksm (shake256_32 (I ++ u32be q ++ dMesg ++ C ++ msg))).length = priv.length :=
    hqCksmLen.trans hprivLen.symm
  have hyLen : (lmotsSignChains I q 0 (lmotsQWithCksm (shake256_32 (I ++ u32be q ++ dMesg ++ C ++ msg))) priv).length = 34 :=
    (lmotsSignChains_length I q 0 _ priv hlenEq).trans hqCksmLen
  have hyElem : (lmotsSignChains I q 0 (lmotsQWithCksm (shake256_32 (I ++ u32be q ++ dMesg ++ C ++ msg))) priv).all (·.length == 32) = true :=
    lmotsSignChains_all_32 I q 0 _ priv hprivElem
  have hwf : lmsWellFormed ⟨lmsShakeM32H5, lmotsShakeN32W8, I, root⟩
      ⟨q, lmotsShakeN32W8, C, lmotsSignChains I q 0 (lmotsQWithCksm (shake256_32 (I ++ u32be q ++ dMesg ++ C ++ msg))) priv, lmsShakeM32H5, path⟩ = true := by
    unfold lmsWellFormed
    simp only [hI, hrootLen, hC, hyLen, hpathLen, hyElem, hpathElem, beq_self_eq_true, Bool.and_true]
  have hrec := lmotsRecover_sign_eq_pub I q 0
    (lmotsQWithCksm (shake256_32 (I ++ u32be q ++ dMesg ++ C ++ msg))) priv hlenEq
  rw [hrec]
  have hroot : lmsMerkleClimb I (32 + q) (lmsLeafHash I q (lmotsDeriveKc I q (lmotsPubChains I q 0 priv))) path = root := hpath
  rw [hroot]
  have hct : ctRootEq root root = true := (ctRootEq_iff_eq root root).mpr rfl
  simp only [h1, h2, hwf, hct, bne_self_eq_false, Bool.or_self, Bool.false_eq_true,
    Bool.not_true, ↓reduceIte]

/-! ============================================================================
    SECTION 3: Zero-Gap `X86_64StoreWorldSem` Machine-Bytes Certification
               for `kernels/crypto/lms_ct_root_eq.nssa` (700 B, 232 B stack)
    ============================================================================ -/

/-- Exact `StoreWorldProg` AST of `kernels/crypto/lms_ct_root_eq.nssa`
(28 slots, 224 B frame, 232 B static stack, 0 callees). -/
def lmsCtRootEqProg : StoreWorldProg where
  numSlots := 28
  frameBytes := 224
  retSlot := 27
  body :=
    .pair
      (.pair
        (.pair
          (.pair
            (.pair (.setConst 4 0#64) (.setConst 5 8#64))
            (.pair (.setConst 6 16#64) (.setConst 7 24#64)))
          (.pair
            (.pair (.setConst 8 32#64) (.setConst 9 40#64))
            (.pair (.setConst 10 48#64) (.setConst 11 56#64))))
        (.pair
          (.pair
            (.pair (.load .ram .u64 12 0 4) (.load .ram .u64 13 0 5))
            (.pair (.load .ram .u64 14 0 6) (.load .ram .u64 15 0 7)))
          (.pair
            (.pair (.load .ram .u64 16 0 8) (.load .ram .u64 17 0 9))
            (.pair (.load .ram .u64 18 0 10) (.load .ram .u64 19 0 11)))))
      (.pair
        (.pair
          (.pair
            (.pair (.binOp .bxor 20 12 16) (.binOp .bxor 21 13 17))
            (.pair (.binOp .bxor 22 14 18) (.binOp .bxor 23 15 19)))
          (.pair
            (.pair (.binOp .bor 24 20 21) (.binOp .bor 25 22 23))
            (.pair (.binOp .bor 26 24 25) (.setConst 27 0#64))))
        (.ifNz 26
          (.pair (.store .ram .u64 1 4 4) (.setConst 27 (0xffffffffffffffdf#64)))
          .nop))

/-- Exact 700-byte x86-64 machine code emitted by `noble-lower compile-store-world`
for `kernels/crypto/lms_ct_root_eq.nssa` (`ssa_blake3 = 2c65104e...`). -/
def lmsCtRootEqChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24],
  [0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x88],
  [0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc0, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x33, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0xb8, 0xdf, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x81, 0xc4, 0xe0, 0x00, 0x00, 0x00, 0x5b, 0xc3]
]

def lmsCtRootEqEntryPre : StoreWorldEntryPre where
  writableConst := [(0, 64), (1, 64)]
  hasWorldToken := true

theorem lmsCtRootEqProg_validated :
    validateStoreWorldLinked lmsCtRootEqProg [] lmsCtRootEqChunks lmsCtRootEqChunks = true := rfl

theorem lmsCtRootEqProg_safe :
    checkStoreWorldSafe lmsCtRootEqProg [] lmsCtRootEqEntryPre = true := rfl

theorem lmsCtRootEqProg_static_stack_bound :
    swStaticStackBound lmsCtRootEqProg [] = 232 := rfl

private theorem bv64_or_eq_zero_iff (a b : BitVec 64) :
    (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at h'
      cases ha : a.getLsbD i <;> simp [ha] at h' ⊢
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero] at h'
      cases hb : b.getLsbD i <;> simp [hb] at h' ⊢
  · rintro ⟨rfl, rfl⟩
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp

private theorem bv64_xor_eq_zero_iff (a b : BitVec 64) :
    (a ^^^ b) = 0#64 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h' := congrArg (fun v : BitVec 64 => v.getLsbD i) h
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero] at h'
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at h' ⊢
  · rintro rfl
    apply BitVec.eq_of_getLsbD_eq; intro i _
    simp

private theorem bv64_or4_xor_eq_zero_iff (a0 b0 a1 b1 a2 b2 a3 b3 : BitVec 64) :
    (((a0 ^^^ b0) ||| (a1 ^^^ b1)) ||| ((a2 ^^^ b2) ||| (a3 ^^^ b3))) = 0#64 ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  rw [bv64_or_eq_zero_iff, bv64_or_eq_zero_iff, bv64_or_eq_zero_iff,
      bv64_xor_eq_zero_iff, bv64_xor_eq_zero_iff, bv64_xor_eq_zero_iff, bv64_xor_eq_zero_iff]
  exact ⟨fun ⟨⟨h0, h1⟩, h2, h3⟩ => ⟨h0, h1, h2, h3⟩, fun ⟨h0, h1, h2, h3⟩ => ⟨⟨h0, h1⟩, h2, h3⟩⟩

private theorem evalSW_pair (lt : List LinkEntry) (s1 s2 : StoreWorldStmt) (env : SlotEnv) (w : World)
    {env1 : SlotEnv} {w1 : World} {res : SlotEnv × World}
    (h1 : evalStoreWorldStmt lt s1 env w = (env1, w1))
    (h2 : evalStoreWorldStmt lt s2 env1 w1 = res) :
    evalStoreWorldStmt lt (.pair s1 s2) env w = res := by
  change (let (e', w') := evalStoreWorldStmt lt s1 env w; evalStoreWorldStmt lt s2 e' w') = res
  rw [h1]; exact h2

private theorem lmsCtRootEqProg_ast_exact (roots out op arg : BitVec 64) (mem : Mem) :
    let tc0 := readU64 mem roots
    let tc1 := readU64 mem (roots + 8#64)
    let tc2 := readU64 mem (roots + 16#64)
    let tc3 := readU64 mem (roots + 24#64)
    let ex0 := readU64 mem (roots + 32#64)
    let ex1 := readU64 mem (roots + 40#64)
    let ex2 := readU64 mem (roots + 48#64)
    let ex3 := readU64 mem (roots + 56#64)
    let diff := (((tc0 ^^^ ex0) ||| (tc1 ^^^ ex1)) ||| ((tc2 ^^^ ex2) ||| (tc3 ^^^ ex3)))
    evalStoreWorldProg lmsCtRootEqProg [] roots out op arg mem =
      if diff != 0#64 then
        ((-33#64 : BitVec 64), writeU64 mem out 0#64)
      else
        (0#64, mem) := by
  dsimp only
  let tc0 := readU64 mem roots
  let tc1 := readU64 mem (roots + 8#64)
  let tc2 := readU64 mem (roots + 16#64)
  let tc3 := readU64 mem (roots + 24#64)
  let ex0 := readU64 mem (roots + 32#64)
  let ex1 := readU64 mem (roots + 40#64)
  let ex2 := readU64 mem (roots + 48#64)
  let ex3 := readU64 mem (roots + 56#64)
  let diff := (((tc0 ^^^ ex0) ||| (tc1 ^^^ ex1)) ||| ((tc2 ^^^ ex2) ||| (tc3 ^^^ ex3)))
  let e0  := initSlotEnv roots out op arg
  let e1  := updateSlot e0 4 0#64
  let e2  := updateSlot e1 5 8#64
  let e3  := updateSlot e2 6 16#64
  let e4  := updateSlot e3 7 24#64
  let e5  := updateSlot e4 8 32#64
  let e6  := updateSlot e5 9 40#64
  let e7  := updateSlot e6 10 48#64
  let e8  := updateSlot e7 11 56#64
  let e9  := updateSlot e8 12 tc0
  let e10 := updateSlot e9 13 tc1
  let e11 := updateSlot e10 14 tc2
  let e12 := updateSlot e11 15 tc3
  let e13 := updateSlot e12 16 ex0
  let e14 := updateSlot e13 17 ex1
  let e15 := updateSlot e14 18 ex2
  let e16 := updateSlot e15 19 ex3
  let e17 := updateSlot e16 20 (tc0 ^^^ ex0)
  let e18 := updateSlot e17 21 (tc1 ^^^ ex1)
  let e19 := updateSlot e18 22 (tc2 ^^^ ex2)
  let e20 := updateSlot e19 23 (tc3 ^^^ ex3)
  let e21 := updateSlot e20 24 ((tc0 ^^^ ex0) ||| (tc1 ^^^ ex1))
  let e22 := updateSlot e21 25 ((tc2 ^^^ ex2) ||| (tc3 ^^^ ex3))
  let e23 := updateSlot e22 26 diff
  let e24 := updateSlot e23 27 0#64
  let w0 : World := { mem := mem }
  have h1 : evalStoreWorldStmt []
      (.pair (.pair (.setConst 4 0#64) (.setConst 5 8#64))
             (.pair (.setConst 6 16#64) (.setConst 7 24#64))) e0 w0 = (e4, w0) := rfl
  have h2 : evalStoreWorldStmt []
      (.pair (.pair (.setConst 8 32#64) (.setConst 9 40#64))
             (.pair (.setConst 10 48#64) (.setConst 11 56#64))) e4 w0 = (e8, w0) := rfl
  have h3 : evalStoreWorldStmt []
      (.pair (.pair (.load .ram .u64 12 0 4) (.load .ram .u64 13 0 5))
             (.pair (.load .ram .u64 14 0 6) (.load .ram .u64 15 0 7))) e8 w0 = (e12, w0) := by
    have hadd0 : roots + 0#64 = roots := BitVec.add_zero roots
    change (updateSlot (updateSlot (updateSlot (updateSlot e8 12 (readU64 mem (roots + 0#64)))
            13 (readU64 mem (roots + 8#64))) 14 (readU64 mem (roots + 16#64))) 15 (readU64 mem (roots + 24#64)), w0)
           = (e12, w0)
    rw [hadd0]
  have h4 : evalStoreWorldStmt []
      (.pair (.pair (.load .ram .u64 16 0 8) (.load .ram .u64 17 0 9))
             (.pair (.load .ram .u64 18 0 10) (.load .ram .u64 19 0 11))) e12 w0 = (e16, w0) := rfl
  have h5 : evalStoreWorldStmt []
      (.pair (.pair (.binOp .bxor 20 12 16) (.binOp .bxor 21 13 17))
             (.pair (.binOp .bxor 22 14 18) (.binOp .bxor 23 15 19))) e16 w0 = (e20, w0) := rfl
  have h6 : evalStoreWorldStmt []
      (.pair (.pair (.binOp .bor 24 20 21) (.binOp .bor 25 22 23))
             (.pair (.binOp .bor 26 24 25) (.setConst 27 0#64))) e20 w0 = (e24, w0) := rfl
  have h7 : evalStoreWorldStmt []
      (.ifNz 26 (.pair (.store .ram .u64 1 4 4) (.setConst 27 (0xffffffffffffffdf#64))) .nop) e24 w0 =
      if diff != 0#64 then
        (updateSlot e24 27 (0xffffffffffffffdf#64), { w0 with mem := writeU64 mem out 0#64 })
      else
        (e24, w0) := by
    have hadd0 : out + 0#64 = out := BitVec.add_zero out
    change (if diff != 0#64 then
              (updateSlot e24 27 (0xffffffffffffffdf#64), { w0 with mem := writeU64 mem (out + 0#64) 0#64 })
            else (e24, w0)) = _
    rw [hadd0]
  have hbody : evalStoreWorldStmt [] lmsCtRootEqProg.body e0 w0 =
      if diff != 0#64 then
        (updateSlot e24 27 (0xffffffffffffffdf#64), { w0 with mem := writeU64 mem out 0#64 })
      else
        (e24, w0) :=
    evalSW_pair [] _ _ e0 w0
      (evalSW_pair [] _ _ e0 w0 (evalSW_pair [] _ _ e0 w0 h1 h2) (evalSW_pair [] _ _ e8 w0 h3 h4))
      (evalSW_pair [] _ _ e16 w0 (evalSW_pair [] _ _ e16 w0 h5 h6) h7)
  unfold evalStoreWorldProg
  rw [show evalStoreWorldStmt [] lmsCtRootEqProg.body (initSlotEnv roots out op arg) { mem := mem } =
        (if diff != 0#64 then
          (updateSlot e24 27 (0xffffffffffffffdf#64), { w0 with mem := writeU64 mem out 0#64 })
        else (e24, w0)) from hbody]
  cases hc : (diff != 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [↓reduceIte]; rfl

/-- **Theorem (`lmsCtRootEq_x86_bytes_sound`)**:
ZERO-GAP End-to-End Machine-Code Certification for `kernels/crypto/lms_ct_root_eq.nssa`!
Certifies the exact 700-byte `noble-lower compile-store-world` x86-64 binary under arbitrary
`havoc` and arbitrary `stackMem0`:
  - Halts within `swStepBound`, preserves SysV AMD64 callee-saved registers & `maxStackUsed ≤ 232`
  - Returns `0#64` with zero memory mutation iff all 256 bits of `Tc[0..32)` equal `T[1][0..32)`
  - Returns `-33#64` and zeroes `out[0..8)` whenever any bit of the 256-bit Merkle root differs! -/
theorem lmsCtRootEq_x86_bytes_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 232 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat lmsCtRootEqEntryPre init writable) :
    let tc0 := readU64 init.mem0 init.rdi
    let tc1 := readU64 init.mem0 (init.rdi + 8#64)
    let tc2 := readU64 init.mem0 (init.rdi + 16#64)
    let tc3 := readU64 init.mem0 (init.rdi + 24#64)
    let ex0 := readU64 init.mem0 (init.rdi + 32#64)
    let ex1 := readU64 init.mem0 (init.rdi + 40#64)
    let ex2 := readU64 init.mem0 (init.rdi + 48#64)
    let ex3 := readU64 init.mem0 (init.rdi + 56#64)
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked lmsCtRootEqChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound lmsCtRootEqProg [] init ∧
      post.halted = true ∧
      ((tc0 = ex0 ∧ tc1 = ex1 ∧ tc2 = ex2 ∧ tc3 = ex3) →
        post.rax = 0#64 ∧ post.mem = init.mem0) ∧
      (¬(tc0 = ex0 ∧ tc1 = ex1 ∧ tc2 = ex2 ∧ tc3 = ex3) →
        post.rax = (-33#64) ∧
        post.mem = writeU64 init.mem0 init.rsi 0#64) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 232 := by
  dsimp only
  intro havoc
  have hsafe := checkStoreWorldSafe_sound lmsCtRootEqProg [] lmsCtRootEqEntryPre
    lmsCtRootEqProg_safe init writable hpre
  have hsound := validateStoreWorldLinked_sound lmsCtRootEqProg []
    lmsCtRootEqChunks lmsCtRootEqChunks
    lmsCtRootEqProg_validated (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign
    (by change swStaticStackBound lmsCtRootEqProg [] ≤ stackLimit
        rw [lmsCtRootEqProg_static_stack_bound]; exact hstack)
    hdisj hsafe havoc
  rcases hsound with ⟨steps, post, hexec, hsteps, hhalt, hrax, hmemPt, hframe,
                      hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  dsimp only [List.map] at hsteps hrax hmemPt hstk
  have hmemEq : post.mem =
      (evalStoreWorldProg lmsCtRootEqProg [] init.rdi init.rsi init.rdx init.rcx init.mem0).2 :=
    funext hmemPt
  have hast := lmsCtRootEqProg_ast_exact init.rdi init.rsi init.rdx init.rcx init.mem0
  dsimp only at hast
  rw [lmsCtRootEqProg_static_stack_bound] at hstk
  refine ⟨steps, post, hexec, hsteps, hhalt, ?_, ?_, hframe,
          hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hstk⟩
  · intro heq
    have hdiff0 := (bv64_or4_xor_eq_zero_iff
      (readU64 init.mem0 init.rdi) (readU64 init.mem0 (init.rdi + 32#64))
      (readU64 init.mem0 (init.rdi + 8#64)) (readU64 init.mem0 (init.rdi + 40#64))
      (readU64 init.mem0 (init.rdi + 16#64)) (readU64 init.mem0 (init.rdi + 48#64))
      (readU64 init.mem0 (init.rdi + 24#64)) (readU64 init.mem0 (init.rdi + 56#64))).mpr heq
    rw [hdiff0] at hast
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hast
    rw [hast] at hrax hmemEq
    exact ⟨hrax, hmemEq⟩
  · intro hne
    have hdiffNe :
        (((readU64 init.mem0 init.rdi ^^^ readU64 init.mem0 (init.rdi + 32#64)) |||
          (readU64 init.mem0 (init.rdi + 8#64) ^^^ readU64 init.mem0 (init.rdi + 40#64))) |||
         ((readU64 init.mem0 (init.rdi + 16#64) ^^^ readU64 init.mem0 (init.rdi + 48#64)) |||
          (readU64 init.mem0 (init.rdi + 24#64) ^^^ readU64 init.mem0 (init.rdi + 56#64)))) ≠ 0#64 :=
      fun h0 => hne ((bv64_or4_xor_eq_zero_iff _ _ _ _ _ _ _ _).mp h0)
    have hcond :
        ((((readU64 init.mem0 init.rdi ^^^ readU64 init.mem0 (init.rdi + 32#64)) |||
          (readU64 init.mem0 (init.rdi + 8#64) ^^^ readU64 init.mem0 (init.rdi + 40#64))) |||
         ((readU64 init.mem0 (init.rdi + 16#64) ^^^ readU64 init.mem0 (init.rdi + 48#64)) |||
          (readU64 init.mem0 (init.rdi + 24#64) ^^^ readU64 init.mem0 (init.rdi + 56#64)))) != 0#64) = true :=
      bne_iff_ne.mpr hdiffNe
    rw [hcond] at hast
    simp only [↓reduceIte] at hast
    rw [hast] at hrax hmemEq
    exact ⟨hrax, hmemEq⟩

/-- **Theorem (`lmsCtRootEq_non_vacuous`)**:
Constructive non-vacuity witness showing all preconditions of
`lmsCtRootEq_x86_bytes_sound` are jointly satisfiable. -/
theorem lmsCtRootEq_non_vacuous :
    ∃ (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat) (_stackMem0 : Mem),
      init.rsp0.toNat % 16 = 8 ∧
      232 ≤ stackLimit ∧
      StackMemDisjoint init.rsp0 stackLimit init.readable writable ∧
      SWEntryPreSat lmsCtRootEqEntryPre init writable := by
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
    · intro p hp; simp [lmsCtRootEqEntryPre] at hp
    · intro p hp
      simp only [lmsCtRootEqEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
      · exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · intro p hp; simp [lmsCtRootEqEntryPre] at hp
    · intro t ht; simp [lmsCtRootEqEntryPre] at ht
    · intro b hb; simp [lmsCtRootEqEntryPre] at hb

end NoblePqcLmsSem
