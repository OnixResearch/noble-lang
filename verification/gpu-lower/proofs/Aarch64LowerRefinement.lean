import Aarch64PureSem

/-!
# Formal Pure Lean 4.35 Machine-Word Refinement for `noble-lower compile-aarch64`

Standalone pure Lean 4.35 formalization (`0 sorry`, `0 admit`, `0 native_decide`, `0 bv_decide`;
`#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`) proving functional
refinement, exact step bounds, memory invariance, and AAPCS64 callee-saved preservation directly
on the exact 32-bit ARMv8-A machine words emitted by `crates/noble-lower/src/aarch64_lower.rs`:

1. **Bit-Exact Verification of the 3 OS Kernels (`Aarch64PureSem`)**:
   - `a64_cap_attenuate`, `a64_mesh_delegate`, and `a64_sip_subsumption` match
     `Aarch64PureSem` word-for-word (`rfl`).
2. **`a64_fnv1a_step_u64` (14 ARM64 machine words = 56 bytes)**:
   - Exact FNV-1a 64-bit byte-mixing step over memory:
     `x0' = (x0 ^^^ zeroExtend 64 (mem x1)) * 0x00000100000001b3#64`.
   - Exact constant step count (`14`), memory invariance (`post.mem = init.mem`),
     and AAPCS64 callee-saved preservation (`x19..x30`, `sp`).
   - Official FNV-1a 64-bit KAT on `"foobar"` (`0x85944171f73967e8`).
3. **`a64_chacha20_quarter_round` (33 ARM64 machine words = 132 bytes)**:
   - Exact RFC 8439 §2.1 ChaCha20 quarter-round over 4 32-bit state words in `x0..x3`:
     `a += b; d ^= a; d <<<= 16; c += d; b ^= c; b <<<= 12; a += b; d ^= a; d <<<= 8; c += d; b ^= c; b <<<= 7`
     modulo `2^32`.
   - Zero branches (data-independent control flow), exact constant step count (`33`),
     memory invariance (`post.mem = init.mem`), and AAPCS64 callee-saved preservation.
   - Official RFC 8439 §2.1.1 Quarter Round KAT (`rfl`).
4. **Fail-Closed Negative Controls**:
   - 1-bit opcode tamper on `a64_fnv1a_step_u64` and `a64_chacha20_quarter_round` rejected.
   - Callee-saved `x19` clobber rejected.
-/

namespace Aarch64LowerRefinement

open Aarch64PureSem

/-! ## 1. Reusable Register / Execution / BitVec Helpers (8 MiB `nanoda_bin`-Safe) -/

private theorem readRegZ_0  (regs : A64RegFile) : readRegZ regs ⟨0, by decide⟩  = regs regX0 := rfl
private theorem readRegZ_1  (regs : A64RegFile) : readRegZ regs ⟨1, by decide⟩  = regs regX1 := rfl
private theorem readRegZ_2  (regs : A64RegFile) : readRegZ regs ⟨2, by decide⟩  = regs regX2 := rfl
private theorem readRegZ_3  (regs : A64RegFile) : readRegZ regs ⟨3, by decide⟩  = regs regX3 := rfl
private theorem readRegZ_4  (regs : A64RegFile) : readRegZ regs ⟨4, by decide⟩  = regs regX4 := rfl
private theorem readRegZ_5  (regs : A64RegFile) : readRegZ regs ⟨5, by decide⟩  = regs regX5 := rfl
private theorem readRegZ_30 (regs : A64RegFile) : readRegZ regs ⟨30, by decide⟩ = regs regLr := rfl

private theorem readRegSp_1 (regs : A64RegFile) (sp : BitVec 64) :
    readRegSp regs sp ⟨1, by decide⟩ = regs regX1 := rfl

private theorem writeRegZ_eq {regs : A64RegFile} {n : Nat} (h : n < 31) (v : BitVec 64) :
    writeRegZ regs ⟨n, by omega⟩ v ⟨n, h⟩ = v := by
  simp [writeRegZ, h]

private theorem writeRegZ_ne {regs : A64RegFile} {n : Nat} (hn : n < 31) (v : BitVec 64)
    (r' : A64Reg) (hne : r'.val ≠ n) :
    writeRegZ regs ⟨n, by omega⟩ v r' = regs r' := by
  simp only [writeRegZ, hn, ↓reduceDIte]
  have hne' : (r' == (⟨n, hn⟩ : A64Reg)) = false := by
    apply beq_false_of_ne
    intro heq
    exact hne (congrArg Fin.val heq)
  simp [hne']

private theorem writeRegSp_lt {regs : A64RegFile} {sp : BitVec 64} {n : Nat} (h : n < 31)
    (v : BitVec 64) :
    writeRegSp regs sp ⟨n, by omega⟩ v = (writeRegZ regs ⟨n, by omega⟩ v, sp) := by
  simp [writeRegSp, writeRegZ, h]

private theorem cs_writeZ {init : A64AbiInit} {regs : A64RegFile}
    (hpres : ∀ s ∈ a64CalleeSavedRegs, regs s = init.regs s)
    (n : Nat) (hn : n < 18) (v : BitVec 64) :
    ∀ s ∈ a64CalleeSavedRegs, writeRegZ regs ⟨n, by omega⟩ v s = init.regs s := by
  intro s hs
  have hge : 19 ≤ s.val := by
    simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  rw [writeRegZ_ne (by omega) v s (by omega)]
  exact hpres s hs

private theorem execA64_step {bytes : List UInt8} {fuel : Nat} {st st' : A64State}
    (hnh : st.halted = false) (hstep : stepOneA64 bytes st = some st') :
    execA64 bytes (fuel + 1) st = execA64 bytes fuel st' := by
  simp [execA64, hnh, hstep]

private theorem execA64_halted {bytes : List UInt8} {fuel : Nat} {st : A64State}
    (hh : st.halted = true) :
    execA64 bytes fuel st = some st := by
  cases fuel <;> simp [execA64, hh]

private theorem mask_ff_getLsbD (i : Nat) :
    (0xff#64 : BitVec 64).getLsbD i = decide (i < 8) := by
  have h : (0xff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 8) := rfl
  rw [h, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h8 : i < 8
  · simp [h8, show i < 64 by omega]
  · simp [h8]

private theorem mask_u32_getLsbD (i : Nat) :
    (0xffffffff#64 : BitVec 64).getLsbD i = decide (i < 32) := by
  have h : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
  rw [h, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h32 : i < 32
  · simp [h32, show i < 64 by omega]
  · simp [h32]

private theorem readMem64Le_and_ff (mem : Mem) (addr : BitVec 64) :
    readMem64Le mem addr &&& 0xff#64 = BitVec.zeroExtend 64 (mem addr).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [readMem64Le, BitVec.add_zero, BitVec.getLsbD_and, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, mask_ff_getLsbD]
  by_cases h8 : i < 8
  · simp [h8, show i < 64 by omega, show i < 16 by omega, show i < 24 by omega,
      show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · simp [h8, BitVec.getLsbD_of_ge (mem addr).toBitVec i (show 8 ≤ i by omega)]

private theorem bv64_shl_eq_mul (x : BitVec 64) (k : Nat) :
    x <<< k = x * BitVec.ofNat 64 (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mul_mod, Nat.mod_eq_of_lt x.isLt]

private theorem fnv1a_shift_add_mul_prime (h : BitVec 64) :
    ((((h + (h <<< 1)) + ((h + (h <<< 1)) <<< 4)) + (h <<< 7)) + (h <<< 8)) + (h <<< 40) =
    h * 0x00000100000001b3#64 := by
  rw [bv64_shl_eq_mul h 1, bv64_shl_eq_mul (h + h * BitVec.ofNat 64 (2 ^ 1)) 4,
      bv64_shl_eq_mul h 7, bv64_shl_eq_mul h 8, bv64_shl_eq_mul h 40]
  have h1 : h + h * BitVec.ofNat 64 (2 ^ 1) = h * 3#64 := by
    calc h + h * BitVec.ofNat 64 (2 ^ 1)
        = h * 1#64 + h * 2#64 := by rw [BitVec.mul_one]
      _ = h * (1#64 + 2#64) := by rw [← BitVec.mul_add]
      _ = h * 3#64 := rfl
  rw [h1]
  have h2 : h * 3#64 + h * 3#64 * BitVec.ofNat 64 (2 ^ 4) = h * 51#64 := by
    calc h * 3#64 + h * 3#64 * BitVec.ofNat 64 (2 ^ 4)
        = h * 3#64 + h * (3#64 * 16#64) := by rw [BitVec.mul_assoc]
      _ = h * (3#64 + 3#64 * 16#64) := by rw [← BitVec.mul_add]
      _ = h * 51#64 := rfl
  rw [h2]
  have h3 : h * 51#64 + h * BitVec.ofNat 64 (2 ^ 7) = h * 179#64 := by
    calc h * 51#64 + h * BitVec.ofNat 64 (2 ^ 7)
        = h * (51#64 + 128#64) := by rw [← BitVec.mul_add]
      _ = h * 179#64 := rfl
  rw [h3]
  have h4 : h * 179#64 + h * BitVec.ofNat 64 (2 ^ 8) = h * 435#64 := by
    calc h * 179#64 + h * BitVec.ofNat 64 (2 ^ 8)
        = h * (179#64 + 256#64) := by rw [← BitVec.mul_add]
      _ = h * 435#64 := rfl
  rw [h4]
  calc h * 435#64 + h * BitVec.ofNat 64 (2 ^ 40)
      = h * (435#64 + BitVec.ofNat 64 (2 ^ 40)) := by rw [← BitVec.mul_add]
    _ = h * 0x00000100000001b3#64 := rfl

private theorem bv64_and_mask32 (x : BitVec 64) :
    x &&& 0xffffffff#64 = BitVec.zeroExtend 64 (BitVec.truncate 32 x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, mask_u32_getLsbD]
  by_cases h32 : i < 32
  · simp [h32, show i < 64 by omega]
  · simp [h32]

private theorem bv64_add_mask32 (a b : BitVec 32) :
    (BitVec.zeroExtend 64 a + BitVec.zeroExtend 64 b) &&& 0xffffffff#64 =
    BitVec.zeroExtend 64 (a + b) := by
  rw [bv64_and_mask32]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.toNat + b.toNat < 2 ^ 64)]

private theorem bv64_xor_zext32 (a b : BitVec 32) :
    BitVec.zeroExtend 64 a ^^^ BitVec.zeroExtend 64 b =
    BitVec.zeroExtend 64 (a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64 <;> simp [h64]

private theorem bv64_rotl32 (z : BitVec 32) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 31) :
    (((BitVec.zeroExtend 64 z) <<< r) ||| ((BitVec.zeroExtend 64 z) >>> (32 - r))) &&& 0xffffffff#64 =
    BitVec.zeroExtend 64 (BitVec.rotateLeft z r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, mask_u32_getLsbD]
  by_cases h32 : i < 32
  · have h64 : i < 64 := by omega
    have hrm : r % 32 = r := Nat.mod_eq_of_lt (by omega)
    rw [show decide (i < 32) = true by simp [h32], Bool.and_true,
        show decide (i < 64) = true by simp [h64], Bool.true_and,
        BitVec.getLsbD_rotateLeft, show decide (i < 32) = true by simp [h32], Bool.true_and, hrm]
    by_cases hlt : i < r
    · have h1 : decide (i < r) = true := by simp [hlt]
      have h2 : decide (32 - r + i < 64) = true := by simp [show 32 - r + i < 64 by omega]
      have hno : ¬ (r ≤ i) := by omega
      simp [h1, h2, hno]
    · have h1 : decide (i < r) = false := by simp [hlt]
      have h2 : decide (i - r < 64) = true := by simp [show i - r < 64 by omega]
      have h3 : z.getLsbD (32 - r + i) = false := BitVec.getLsbD_of_ge z (32 - r + i) (by omega)
      simp [h1, h2, h3]
  · have h32f : decide (i < 32) = false := by simp [h32]
    have hrot : (BitVec.rotateLeft z r).getLsbD i = false :=
      BitVec.getLsbD_of_ge (BitVec.rotateLeft z r) i (by omega)
    simp [h32f, hrot]

/-! ## 2. Bit-Exact Match of the 3 OS Kernels with `Aarch64PureSem` -/

/-- Exact 32-bit words emitted by `noble-lower compile-aarch64 --kernel a64_cap_attenuate`. -/
def a64_lowered_cap_attenuate_words : List UInt32 :=
  [ 0x92401021, 0x8a010000, 0xd65f03c0 ]

/-- Exact 32-bit words emitted by `noble-lower compile-aarch64 --kernel a64_mesh_delegate`. -/
def a64_lowered_mesh_delegate_words : List UInt32 :=
  [ 0x927c0003, 0xb40000a3, 0xf1001c5f, 0x540000a8, 0x8a010000,
    0xd65f03c0, 0x928003a0, 0xd65f03c0, 0x928003e0, 0xd65f03c0 ]

/-- Exact 32-bit words emitted by `noble-lower compile-aarch64 --kernel a64_sip_subsumption`. -/
def a64_lowered_sip_subsumption_words : List UInt32 :=
  [ 0x8a010006, 0xeb0000df, 0x540000e1, 0xeb03005f, 0x540000a8,
    0xeb05009f, 0x54000068, 0xd2800000, 0xd65f03c0, 0x92800240, 0xd65f03c0 ]

theorem a64_lowered_cap_attenuate_matches_pure_sem :
    a64_lowered_cap_attenuate_words = Aarch64PureSem.a64_cap_attenuate_words := rfl

theorem a64_lowered_mesh_delegate_matches_pure_sem :
    a64_lowered_mesh_delegate_words = Aarch64PureSem.a64_mesh_delegate_words := rfl

theorem a64_lowered_sip_subsumption_matches_pure_sem :
    a64_lowered_sip_subsumption_words = Aarch64PureSem.a64_sip_subsumption_words := rfl

/-! ## 3. Kernel 4: `a64_fnv1a_step_u64` (14 ARM64 Machine Words = 56 Bytes) -/

/-- Official FNV-1a 64-bit offset basis (`0xcbf29ce484222325`). -/
def fnv1aOffsetBasis64 : BitVec 64 := 0xcbf29ce484222325#64

/-- Official FNV-1a 64-bit prime (`0x00000100000001b3`). -/
def fnv1aPrime64 : BitVec 64 := 0x00000100000001b3#64

/-- Portable target-agnostic FNV-1a 64-bit byte-mixing step specification. -/
def fnv1aStep64Spec (hash : BitVec 64) (byte : UInt8) : BitVec 64 :=
  (hash ^^^ BitVec.zeroExtend 64 byte.toBitVec) * fnv1aPrime64

/-- Reference FNV-1a 64-bit digest over a byte list. -/
def fnv1aHashBytesSpec (bs : List UInt8) : BitVec 64 :=
  bs.foldl fnv1aStep64Spec fnv1aOffsetBasis64

/-- Official FNV-1a 64-bit KAT: `FNV-1a("foobar") = 0x85944171f73967e8`. -/
theorem a64_fnv1a_kat_foobar :
    fnv1aHashBytesSpec [102, 111, 111, 98, 97, 114] = 0x85944171f73967e8#64 := rfl

/-- Exact 32-bit ARM64 machine words emitted by
    `noble-lower compile-aarch64 --kernel a64_fnv1a_step_u64` (14 words = 56 bytes). -/
def a64_fnv1a_step_u64_words : List UInt32 :=
  [ 0x39400021, -- 0x00: ldrb w1, [x1, #0]  (single-byte load; zero over-read into guard pages)
    0x92401c21, -- 0x04: and  x1, x1, #0xff
    0xca010000, -- 0x08: eor  x0, x0, x1
    0xd37ff802, -- 0x0c: lsl  x2, x0, #1
    0x8b020002, -- 0x10: add  x2, x0, x2
    0xd37cec43, -- 0x14: lsl  x3, x2, #4
    0x8b030042, -- 0x18: add  x2, x2, x3
    0xd379e003, -- 0x1c: lsl  x3, x0, #7
    0x8b030042, -- 0x20: add  x2, x2, x3
    0xd378dc03, -- 0x24: lsl  x3, x0, #8
    0x8b030042, -- 0x28: add  x2, x2, x3
    0xd3585c03, -- 0x2c: lsl  x3, x0, #40
    0x8b030040, -- 0x30: add  x0, x2, x3
    0xd65f03c0  -- 0x34: ret
  ]

def a64_fnv1a_step_u64_bytes : List UInt8 :=
  wordsToLeBytes a64_fnv1a_step_u64_words

theorem a64_fnv1a_step_u64_validates :
    validateA64Words a64_fnv1a_step_u64_words = true := rfl

private theorem fnv_dec_0  : fetchDecodeA64 a64_fnv1a_step_u64_bytes 0  = some (.ldrbU8 ⟨1, by decide⟩ ⟨1, by decide⟩ 0#12) := rfl
private theorem fnv_dec_4  : fetchDecodeA64 a64_fnv1a_step_u64_bytes 4  = some (.andImm ⟨1, by decide⟩ ⟨1, by decide⟩ 0xff#64) := rfl
private theorem fnv_dec_8  : fetchDecodeA64 a64_fnv1a_step_u64_bytes 8  = some (.eorReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem fnv_dec_12 : fetchDecodeA64 a64_fnv1a_step_u64_bytes 12 = some (.lslImm ⟨2, by decide⟩ ⟨0, by decide⟩ 1) := rfl
private theorem fnv_dec_16 : fetchDecodeA64 a64_fnv1a_step_u64_bytes 16 = some (.addReg ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩) := rfl
private theorem fnv_dec_20 : fetchDecodeA64 a64_fnv1a_step_u64_bytes 20 = some (.lslImm ⟨3, by decide⟩ ⟨2, by decide⟩ 4) := rfl
private theorem fnv_dec_24 : fetchDecodeA64 a64_fnv1a_step_u64_bytes 24 = some (.addReg ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) := rfl
private theorem fnv_dec_28 : fetchDecodeA64 a64_fnv1a_step_u64_bytes 28 = some (.lslImm ⟨3, by decide⟩ ⟨0, by decide⟩ 7) := rfl
private theorem fnv_dec_32 : fetchDecodeA64 a64_fnv1a_step_u64_bytes 32 = some (.addReg ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) := rfl
private theorem fnv_dec_36 : fetchDecodeA64 a64_fnv1a_step_u64_bytes 36 = some (.lslImm ⟨3, by decide⟩ ⟨0, by decide⟩ 8) := rfl
private theorem fnv_dec_40 : fetchDecodeA64 a64_fnv1a_step_u64_bytes 40 = some (.addReg ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) := rfl
private theorem fnv_dec_44 : fetchDecodeA64 a64_fnv1a_step_u64_bytes 44 = some (.lslImm ⟨3, by decide⟩ ⟨0, by decide⟩ 40) := rfl
private theorem fnv_dec_48 : fetchDecodeA64 a64_fnv1a_step_u64_bytes 48 = some (.addReg ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) := rfl
private theorem fnv_dec_52 : fetchDecodeA64 a64_fnv1a_step_u64_bytes 52 = some (.ret ⟨30, by decide⟩) := rfl

private theorem zeroExtend_byte_and_ff (b : UInt8) :
    BitVec.zeroExtend 64 b.toBitVec &&& 0xff#64 = BitVec.zeroExtend 64 b.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have hlt : b.toBitVec.toNat < 256 := b.toBitVec.isLt
  have hmod : b.toBitVec.toNat % 2 ^ 64 = b.toBitVec.toNat := Nat.mod_eq_of_lt (by omega)
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hmod]
  change b.toBitVec.toNat &&& (2 ^ 8 - 1) = b.toBitVec.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt hlt

/-- End-to-end pure Lean 4.35 permission-checked refinement proof for `a64_fnv1a_step_u64`
    directly on its 14 emitted ARM64 machine words (`56` bytes):
    - Requires ONLY **1 readable byte** at `x1` (`MemReadableRange auth (init.regs regX1) 1`),
      NOT 8 bytes (safe right next to a `PROT_NONE` guard page!)
    - Exact return value `x0 = fnv1aStep64Spec (init.regs regX0) (init.mem (init.regs regX1))`
    - Exact constant step count (`14`)
    - Read-only memory invariance (`post.mem = init.mem`)
    - Strict AAPCS64 callee-saved preservation (`x19..x30`, `sp`). -/
theorem a64_fnv1a_step_u64_sound_auth (auth : MemAuth) (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init)
    (hread1 : MemReadableRange auth (init.regs regX1) 1)
    (hfuel : 14 ≤ fuel) :
    ∃ post,
      execA64AbiAuth auth a64_fnv1a_step_u64_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = fnv1aStep64Spec (init.regs regX0) (init.mem (init.regs regX1)) ∧
      post.steps = 14 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 14 := ⟨fuel - 14, by omega⟩
  unfold execA64AbiAuth initA64State
  let h0 := init.regs regX0
  let ptr := init.regs regX1
  let b64 := BitVec.zeroExtend 64 (init.mem ptr).toBitVec
  let h := h0 ^^^ b64
  have hcan0 : auth.canRead ptr = true := by
    have hr := hread1 0 (by omega)
    simpa [ptr, BitVec.add_zero] using hr
  -- Step 1 (0x00): ldrb w1, [x1, #0]  (checks strictly 1 byte: auth.canRead ptr)
  have hs0 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := init.regs, sp := init.sp, pc := 0#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 0, halted := false } =
      some { regs := writeRegZ init.regs ⟨1, by decide⟩ b64,
             sp := init.sp, pc := 4#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } := by
    have hzero : ptr + BitVec.zeroExtend 64 0#12 = ptr := by
      rw [show (BitVec.zeroExtend 64 0#12 : BitVec 64) = 0#64 by rfl, BitVec.add_zero]
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod,
      fnv_dec_0, stepInstrA64Auth, stepInstrA64, readRegSp_1, show init.regs regX1 = ptr from rfl,
      hzero, hcan0]
    rfl
  rw [execA64Auth_step rfl hs0]
  let r1 := writeRegZ init.regs ⟨1, by decide⟩ b64
  have hr1_0 : r1 regX0 = h0 := writeRegZ_ne (by decide) _ regX0 (by decide)
  have hr1_1 : r1 regX1 = b64 := writeRegZ_eq (by decide) _
  -- Step 2 (0x04): and x1, x1, #0xff
  have hs1 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := r1, sp := init.sp, pc := 4#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } =
      some { regs := writeRegZ r1 ⟨1, by decide⟩ b64,
             sp := init.sp, pc := 8#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } := by
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte,
      show (4#64 : BitVec 64).toNat = 4 by rfl, fnv_dec_4, stepInstrA64Auth, stepInstrA64,
      readRegZ_1, hr1_1]
    rw [writeRegSp_lt (by decide), zeroExtend_byte_and_ff]
    rfl
  rw [execA64Auth_step rfl hs1]
  let r2 := writeRegZ r1 ⟨1, by decide⟩ b64
  have hr2_0 : r2 regX0 = h0 := Eq.trans (writeRegZ_ne (n := 1) (by decide) _ regX0 (by decide)) hr1_0
  have hr2_1 : r2 regX1 = b64 := writeRegZ_eq (n := 1) (by decide) _
  -- Step 3 (0x08): eor x0, x0, x1
  have hs2 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := r2, sp := init.sp, pc := 8#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } =
      some { regs := writeRegZ r2 ⟨0, by decide⟩ h,
             sp := init.sp, pc := 12#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false } := by
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte,
      show (8#64 : BitVec 64).toNat = 8 by rfl, fnv_dec_8, stepInstrA64Auth, stepInstrA64,
      readRegZ_0, readRegZ_1, hr2_0, hr2_1]
    rfl
  rw [execA64Auth_step rfl hs2]
  let r3 := writeRegZ r2 ⟨0, by decide⟩ h
  have hr3_0 : r3 regX0 = h := writeRegZ_eq (n := 0) (by decide) _
  -- Step 4 (0x0c): lsl x2, x0, #1
  have hs3 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := r3, sp := init.sp, pc := 12#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false } =
      some { regs := writeRegZ r3 ⟨2, by decide⟩ (h <<< 1),
             sp := init.sp, pc := 16#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 4, halted := false } := by
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte,
      show (12#64 : BitVec 64).toNat = 12 by rfl, fnv_dec_12, stepInstrA64Auth, stepInstrA64,
      readRegZ_0, hr3_0]
    rfl
  rw [execA64Auth_step rfl hs3]
  let r4 := writeRegZ r3 ⟨2, by decide⟩ (h <<< 1)
  have hr4_0 : r4 regX0 = h := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX0 (by decide)) hr3_0
  have hr4_2 : r4 regX2 = h <<< 1 := writeRegZ_eq (n := 2) (by decide) _
  -- Step 5 (0x10): add x2, x0, x2
  let t1 := h + (h <<< 1)
  have hs4 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := r4, sp := init.sp, pc := 16#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 4, halted := false } =
      some { regs := writeRegZ r4 ⟨2, by decide⟩ t1,
             sp := init.sp, pc := 20#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 5, halted := false } := by
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte,
      show (16#64 : BitVec 64).toNat = 16 by rfl, fnv_dec_16, stepInstrA64Auth, stepInstrA64,
      readRegZ_0, readRegZ_2, hr4_0, hr4_2]
    rfl
  rw [execA64Auth_step rfl hs4]
  let r5 := writeRegZ r4 ⟨2, by decide⟩ t1
  have hr5_0 : r5 regX0 = h := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX0 (by decide)) hr4_0
  have hr5_2 : r5 regX2 = t1 := writeRegZ_eq (n := 2) (by decide) _
  -- Step 6 (0x14): lsl x3, x2, #4
  have hs5 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := r5, sp := init.sp, pc := 20#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 5, halted := false } =
      some { regs := writeRegZ r5 ⟨3, by decide⟩ (t1 <<< 4),
             sp := init.sp, pc := 24#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 6, halted := false } := by
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte,
      show (20#64 : BitVec 64).toNat = 20 by rfl, fnv_dec_20, stepInstrA64Auth, stepInstrA64,
      readRegZ_2, hr5_2]
    rfl
  rw [execA64Auth_step rfl hs5]
  let r6 := writeRegZ r5 ⟨3, by decide⟩ (t1 <<< 4)
  have hr6_0 : r6 regX0 = h := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX0 (by decide)) hr5_0
  have hr6_2 : r6 regX2 = t1 := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX2 (by decide)) hr5_2
  have hr6_3 : r6 regX3 = t1 <<< 4 := writeRegZ_eq (n := 3) (by decide) _
  -- Step 7 (0x18): add x2, x2, x3
  let t2 := t1 + (t1 <<< 4)
  have hs6 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := r6, sp := init.sp, pc := 24#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 6, halted := false } =
      some { regs := writeRegZ r6 ⟨2, by decide⟩ t2,
             sp := init.sp, pc := 28#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 7, halted := false } := by
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte,
      show (24#64 : BitVec 64).toNat = 24 by rfl, fnv_dec_24, stepInstrA64Auth, stepInstrA64,
      readRegZ_2, readRegZ_3, hr6_2, hr6_3]
    rfl
  rw [execA64Auth_step rfl hs6]
  let r7 := writeRegZ r6 ⟨2, by decide⟩ t2
  have hr7_0 : r7 regX0 = h := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX0 (by decide)) hr6_0
  have hr7_2 : r7 regX2 = t2 := writeRegZ_eq (n := 2) (by decide) _
  -- Step 8 (0x1c): lsl x3, x0, #7
  have hs7 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := r7, sp := init.sp, pc := 28#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 7, halted := false } =
      some { regs := writeRegZ r7 ⟨3, by decide⟩ (h <<< 7),
             sp := init.sp, pc := 32#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 8, halted := false } := by
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte,
      show (28#64 : BitVec 64).toNat = 28 by rfl, fnv_dec_28, stepInstrA64Auth, stepInstrA64,
      readRegZ_0, hr7_0]
    rfl
  rw [execA64Auth_step rfl hs7]
  let r8 := writeRegZ r7 ⟨3, by decide⟩ (h <<< 7)
  have hr8_0 : r8 regX0 = h := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX0 (by decide)) hr7_0
  have hr8_2 : r8 regX2 = t2 := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX2 (by decide)) hr7_2
  have hr8_3 : r8 regX3 = h <<< 7 := writeRegZ_eq (n := 3) (by decide) _
  -- Step 9 (0x20): add x2, x2, x3
  let t3 := t2 + (h <<< 7)
  have hs8 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := r8, sp := init.sp, pc := 32#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 8, halted := false } =
      some { regs := writeRegZ r8 ⟨2, by decide⟩ t3,
             sp := init.sp, pc := 36#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 9, halted := false } := by
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte,
      show (32#64 : BitVec 64).toNat = 32 by rfl, fnv_dec_32, stepInstrA64Auth, stepInstrA64,
      readRegZ_2, readRegZ_3, hr8_2, hr8_3]
    rfl
  rw [execA64Auth_step rfl hs8]
  let r9 := writeRegZ r8 ⟨2, by decide⟩ t3
  have hr9_0 : r9 regX0 = h := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX0 (by decide)) hr8_0
  have hr9_2 : r9 regX2 = t3 := writeRegZ_eq (n := 2) (by decide) _
  -- Step 10 (0x24): lsl x3, x0, #8
  have hs9 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := r9, sp := init.sp, pc := 36#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 9, halted := false } =
      some { regs := writeRegZ r9 ⟨3, by decide⟩ (h <<< 8),
             sp := init.sp, pc := 40#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 10, halted := false } := by
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte,
      show (36#64 : BitVec 64).toNat = 36 by rfl, fnv_dec_36, stepInstrA64Auth, stepInstrA64,
      readRegZ_0, hr9_0]
    rfl
  rw [execA64Auth_step rfl hs9]
  let r10 := writeRegZ r9 ⟨3, by decide⟩ (h <<< 8)
  have hr10_0 : r10 regX0 = h := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX0 (by decide)) hr9_0
  have hr10_2 : r10 regX2 = t3 := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX2 (by decide)) hr9_2
  have hr10_3 : r10 regX3 = h <<< 8 := writeRegZ_eq (n := 3) (by decide) _
  -- Step 11 (0x28): add x2, x2, x3
  let t4 := t3 + (h <<< 8)
  have hs10 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := r10, sp := init.sp, pc := 40#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 10, halted := false } =
      some { regs := writeRegZ r10 ⟨2, by decide⟩ t4,
             sp := init.sp, pc := 44#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 11, halted := false } := by
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte,
      show (40#64 : BitVec 64).toNat = 40 by rfl, fnv_dec_40, stepInstrA64Auth, stepInstrA64,
      readRegZ_2, readRegZ_3, hr10_2, hr10_3]
    rfl
  rw [execA64Auth_step rfl hs10]
  let r11 := writeRegZ r10 ⟨2, by decide⟩ t4
  have hr11_0 : r11 regX0 = h := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX0 (by decide)) hr10_0
  have hr11_2 : r11 regX2 = t4 := writeRegZ_eq (n := 2) (by decide) _
  -- Step 12 (0x2c): lsl x3, x0, #40
  have hs11 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := r11, sp := init.sp, pc := 44#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 11, halted := false } =
      some { regs := writeRegZ r11 ⟨3, by decide⟩ (h <<< 40),
             sp := init.sp, pc := 48#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 12, halted := false } := by
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte,
      show (44#64 : BitVec 64).toNat = 44 by rfl, fnv_dec_44, stepInstrA64Auth, stepInstrA64,
      readRegZ_0, hr11_0]
    rfl
  rw [execA64Auth_step rfl hs11]
  let r12 := writeRegZ r11 ⟨3, by decide⟩ (h <<< 40)
  have hr12_2 : r12 regX2 = t4 := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX2 (by decide)) hr11_2
  have hr12_3 : r12 regX3 = h <<< 40 := writeRegZ_eq (n := 3) (by decide) _
  -- Step 13 (0x30): add x0, x2, x3
  let res := t4 + (h <<< 40)
  have hs12 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := r12, sp := init.sp, pc := 48#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 12, halted := false } =
      some { regs := writeRegZ r12 ⟨0, by decide⟩ res,
             sp := init.sp, pc := 52#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 13, halted := false } := by
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte,
      show (48#64 : BitVec 64).toNat = 48 by rfl, fnv_dec_48, stepInstrA64Auth, stepInstrA64,
      readRegZ_2, readRegZ_3, hr12_2, hr12_3]
    rfl
  rw [execA64Auth_step rfl hs12]
  let r13 := writeRegZ r12 ⟨0, by decide⟩ res
  -- Callee-saved register preservation chain
  have hcs1  : ∀ s ∈ a64CalleeSavedRegs, r1  s = init.regs s := cs_writeZ (fun _ _ => rfl) 1 (by decide) _
  have hcs2  : ∀ s ∈ a64CalleeSavedRegs, r2  s = init.regs s := cs_writeZ hcs1  1 (by decide) _
  have hcs3  : ∀ s ∈ a64CalleeSavedRegs, r3  s = init.regs s := cs_writeZ hcs2  0 (by decide) _
  have hcs4  : ∀ s ∈ a64CalleeSavedRegs, r4  s = init.regs s := cs_writeZ hcs3  2 (by decide) _
  have hcs5  : ∀ s ∈ a64CalleeSavedRegs, r5  s = init.regs s := cs_writeZ hcs4  2 (by decide) _
  have hcs6  : ∀ s ∈ a64CalleeSavedRegs, r6  s = init.regs s := cs_writeZ hcs5  3 (by decide) _
  have hcs7  : ∀ s ∈ a64CalleeSavedRegs, r7  s = init.regs s := cs_writeZ hcs6  2 (by decide) _
  have hcs8  : ∀ s ∈ a64CalleeSavedRegs, r8  s = init.regs s := cs_writeZ hcs7  3 (by decide) _
  have hcs9  : ∀ s ∈ a64CalleeSavedRegs, r9  s = init.regs s := cs_writeZ hcs8  2 (by decide) _
  have hcs10 : ∀ s ∈ a64CalleeSavedRegs, r10 s = init.regs s := cs_writeZ hcs9  3 (by decide) _
  have hcs11 : ∀ s ∈ a64CalleeSavedRegs, r11 s = init.regs s := cs_writeZ hcs10 2 (by decide) _
  have hcs12 : ∀ s ∈ a64CalleeSavedRegs, r12 s = init.regs s := cs_writeZ hcs11 3 (by decide) _
  have hcs13 : ∀ s ∈ a64CalleeSavedRegs, r13 s = init.regs s := cs_writeZ hcs12 0 (by decide) _
  have hr13_lr : r13 regLr = init.retAddr := by
    rw [hcs13 regLr (by simp [a64CalleeSavedRegs, regLr])]
    exact hpre
  -- Step 14 (0x34): ret
  have hs13 : stepOneA64Auth auth a64_fnv1a_step_u64_bytes
      { regs := r13, sp := init.sp, pc := 52#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 13, halted := false } =
      some { regs := r13, sp := init.sp, pc := init.retAddr, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 14, halted := true } := by
    simp only [stepOneA64Auth, Bool.false_eq_true, ↓reduceIte,
      show (52#64 : BitVec 64).toNat = 52 by rfl, fnv_dec_52, stepInstrA64Auth, stepInstrA64,
      readRegZ_30, hr13_lr, decide_true]
  rw [execA64Auth_step rfl hs13, execA64Auth_halted rfl]
  refine ⟨_, rfl, rfl, ?_, rfl, rfl, ⟨hcs13, rfl⟩⟩
  have hr13_0 : r13 regX0 = res := writeRegZ_eq (n := 0) (by decide) _
  dsimp only
  rw [hr13_0]
  exact fnv1a_shift_add_mul_prime h

/-- Corollary: unguarded `execA64Abi` soundness for `a64_fnv1a_step_u64` (obtained by
    instantiating `a64_fnv1a_step_u64_sound_auth` with `MemAuth.allowAll`). -/
theorem a64_fnv1a_step_u64_sound (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 14 ≤ fuel) :
    ∃ post,
      execA64Abi a64_fnv1a_step_u64_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = fnv1aStep64Spec (init.regs regX0) (init.mem (init.regs regX1)) ∧
      post.steps = 14 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post := by
  simpa [execA64AbiAuth_allowAll] using
    a64_fnv1a_step_u64_sound_auth MemAuth.allowAll init fuel hpre (fun _ _ => rfl) hfuel

/-! ## 4. Kernel 5: `a64_chacha20_quarter_round` (RFC 8439 §2.1, 33 Words = 132 Bytes) -/

/-- Exact RFC 8439 §2.1 ChaCha20 quarter-round specification over 4 32-bit state words:
    `a += b; d ^= a; d <<<= 16;`
    `c += d; b ^= c; b <<<= 12;`
    `a += b; d ^= a; d <<<= 8;`
    `c += d; b ^= c; b <<<= 7;` (all arithmetic modulo `2^32`). -/
def chacha20QuarterRoundSpec (a b c d : BitVec 32) :
    BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b
  let d1 := BitVec.rotateLeft (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := BitVec.rotateLeft (b ^^^ c1) 12
  let a2 := a1 + b1
  let d2 := BitVec.rotateLeft (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := BitVec.rotateLeft (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

/-- Official RFC 8439 §2.1.1 ChaCha20 Quarter Round test vector (`rfl`). -/
theorem a64_chacha20_quarter_round_kat_rfc8439 :
    chacha20QuarterRoundSpec 0x11111111#32 0x01020304#32 0x9b8d6f43#32 0x01234567#32 =
    (0xea2a92f4#32, 0xcb1cf8ce#32, 0x4581472e#32, 0x5881c4bb#32) := rfl

/-- Exact 32-bit ARM64 machine words emitted by
    `noble-lower compile-aarch64 --kernel a64_chacha20_quarter_round` (33 words = 132 bytes,
    zero branches / constant-time). -/
def a64_chacha20_quarter_round_words : List UInt32 :=
  [ 0x92407c00, -- 0x00: and x0, x0, #0xffffffff
    0x92407c21, -- 0x04: and x1, x1, #0xffffffff
    0x92407c42, -- 0x08: and x2, x2, #0xffffffff
    0x92407c63, -- 0x0c: and x3, x3, #0xffffffff
    -- Micro-step 1: a += b; d ^= a; d <<<= 16
    0x8b010000, -- 0x10: add x0, x0, x1
    0x92407c00, -- 0x14: and x0, x0, #0xffffffff
    0xca000063, -- 0x18: eor x3, x3, x0
    0xd370bc64, -- 0x1c: lsl x4, x3, #16
    0xd350fc65, -- 0x20: lsr x5, x3, #16
    0xaa050083, -- 0x24: orr x3, x4, x5
    0x92407c63, -- 0x28: and x3, x3, #0xffffffff
    -- Micro-step 2: c += d; b ^= c; b <<<= 12
    0x8b030042, -- 0x2c: add x2, x2, x3
    0x92407c42, -- 0x30: and x2, x2, #0xffffffff
    0xca020021, -- 0x34: eor x1, x1, x2
    0xd374cc24, -- 0x38: lsl x4, x1, #12
    0xd354fc25, -- 0x3c: lsr x5, x1, #20
    0xaa050081, -- 0x40: orr x1, x4, x5
    0x92407c21, -- 0x44: and x1, x1, #0xffffffff
    -- Micro-step 3: a += b; d ^= a; d <<<= 8
    0x8b010000, -- 0x48: add x0, x0, x1
    0x92407c00, -- 0x4c: and x0, x0, #0xffffffff
    0xca000063, -- 0x50: eor x3, x3, x0
    0xd378dc64, -- 0x54: lsl x4, x3, #8
    0xd358fc65, -- 0x58: lsr x5, x3, #24
    0xaa050083, -- 0x5c: orr x3, x4, x5
    0x92407c63, -- 0x60: and x3, x3, #0xffffffff
    -- Micro-step 4: c += d; b ^= c; b <<<= 7
    0x8b030042, -- 0x64: add x2, x2, x3
    0x92407c42, -- 0x68: and x2, x2, #0xffffffff
    0xca020021, -- 0x6c: eor x1, x1, x2
    0xd379e024, -- 0x70: lsl x4, x1, #7
    0xd359fc25, -- 0x74: lsr x5, x1, #25
    0xaa050081, -- 0x78: orr x1, x4, x5
    0x92407c21, -- 0x7c: and x1, x1, #0xffffffff
    0xd65f03c0  -- 0x80: ret
  ]

def a64_chacha20_quarter_round_bytes : List UInt8 :=
  wordsToLeBytes a64_chacha20_quarter_round_words

theorem a64_chacha20_quarter_round_validates :
    validateA64Words a64_chacha20_quarter_round_words = true := rfl

-- Factored per-PC decode lemmas (keeps `nanoda_bin` stack tiny under strict 8 MiB limit)
private theorem qr_dec_0   : fetchDecodeA64 a64_chacha20_quarter_round_bytes 0   = some (.andImm ⟨0, by decide⟩ ⟨0, by decide⟩ 0xffffffff#64) := rfl
private theorem qr_dec_4   : fetchDecodeA64 a64_chacha20_quarter_round_bytes 4   = some (.andImm ⟨1, by decide⟩ ⟨1, by decide⟩ 0xffffffff#64) := rfl
private theorem qr_dec_8   : fetchDecodeA64 a64_chacha20_quarter_round_bytes 8   = some (.andImm ⟨2, by decide⟩ ⟨2, by decide⟩ 0xffffffff#64) := rfl
private theorem qr_dec_12  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 12  = some (.andImm ⟨3, by decide⟩ ⟨3, by decide⟩ 0xffffffff#64) := rfl

private theorem qr_dec_16  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 16  = some (.addReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem qr_dec_20  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 20  = some (.andImm ⟨0, by decide⟩ ⟨0, by decide⟩ 0xffffffff#64) := rfl
private theorem qr_dec_24  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 24  = some (.eorReg ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩) := rfl
private theorem qr_dec_28  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 28  = some (.lslImm ⟨4, by decide⟩ ⟨3, by decide⟩ 16) := rfl
private theorem qr_dec_32  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 32  = some (.lsrImm ⟨5, by decide⟩ ⟨3, by decide⟩ 16) := rfl
private theorem qr_dec_36  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 36  = some (.orrReg ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩) := rfl
private theorem qr_dec_40  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 40  = some (.andImm ⟨3, by decide⟩ ⟨3, by decide⟩ 0xffffffff#64) := rfl

private theorem qr_dec_44  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 44  = some (.addReg ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) := rfl
private theorem qr_dec_48  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 48  = some (.andImm ⟨2, by decide⟩ ⟨2, by decide⟩ 0xffffffff#64) := rfl
private theorem qr_dec_52  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 52  = some (.eorReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) := rfl
private theorem qr_dec_56  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 56  = some (.lslImm ⟨4, by decide⟩ ⟨1, by decide⟩ 12) := rfl
private theorem qr_dec_60  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 60  = some (.lsrImm ⟨5, by decide⟩ ⟨1, by decide⟩ 20) := rfl
private theorem qr_dec_64  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 64  = some (.orrReg ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩) := rfl
private theorem qr_dec_68  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 68  = some (.andImm ⟨1, by decide⟩ ⟨1, by decide⟩ 0xffffffff#64) := rfl

private theorem qr_dec_72  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 72  = some (.addReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem qr_dec_76  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 76  = some (.andImm ⟨0, by decide⟩ ⟨0, by decide⟩ 0xffffffff#64) := rfl
private theorem qr_dec_80  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 80  = some (.eorReg ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩) := rfl
private theorem qr_dec_84  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 84  = some (.lslImm ⟨4, by decide⟩ ⟨3, by decide⟩ 8) := rfl
private theorem qr_dec_88  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 88  = some (.lsrImm ⟨5, by decide⟩ ⟨3, by decide⟩ 24) := rfl
private theorem qr_dec_92  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 92  = some (.orrReg ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩) := rfl
private theorem qr_dec_96  : fetchDecodeA64 a64_chacha20_quarter_round_bytes 96  = some (.andImm ⟨3, by decide⟩ ⟨3, by decide⟩ 0xffffffff#64) := rfl

private theorem qr_dec_100 : fetchDecodeA64 a64_chacha20_quarter_round_bytes 100 = some (.addReg ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) := rfl
private theorem qr_dec_104 : fetchDecodeA64 a64_chacha20_quarter_round_bytes 104 = some (.andImm ⟨2, by decide⟩ ⟨2, by decide⟩ 0xffffffff#64) := rfl
private theorem qr_dec_108 : fetchDecodeA64 a64_chacha20_quarter_round_bytes 108 = some (.eorReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) := rfl
private theorem qr_dec_112 : fetchDecodeA64 a64_chacha20_quarter_round_bytes 112 = some (.lslImm ⟨4, by decide⟩ ⟨1, by decide⟩ 7) := rfl
private theorem qr_dec_116 : fetchDecodeA64 a64_chacha20_quarter_round_bytes 116 = some (.lsrImm ⟨5, by decide⟩ ⟨1, by decide⟩ 25) := rfl
private theorem qr_dec_120 : fetchDecodeA64 a64_chacha20_quarter_round_bytes 120 = some (.orrReg ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩) := rfl
private theorem qr_dec_124 : fetchDecodeA64 a64_chacha20_quarter_round_bytes 124 = some (.andImm ⟨1, by decide⟩ ⟨1, by decide⟩ 0xffffffff#64) := rfl

private theorem qr_dec_128 : fetchDecodeA64 a64_chacha20_quarter_round_bytes 128 = some (.ret ⟨30, by decide⟩) := rfl

private theorem bv64_ofNat_toNat_lt {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_ofNat_add_4 (n : Nat) :
    BitVec.ofNat 64 n + 4#64 = BitVec.ofNat 64 (n + 4) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

/-- Factored 7-step ChaCha20 micro-round lemma for `a += b; d ^= a; d <<<= r` (`x0, x1, x3`). -/
private theorem qr_micro_013
    (init : A64AbiInit) (regs : A64RegFile) (pc0 r steps fuel : Nat)
    (hpc : pc0 + 28 < 2 ^ 64) (hr1 : 1 ≤ r) (hr2 : r ≤ 31)
    (a b c d : BitVec 32)
    (ha : regs regX0 = BitVec.zeroExtend 64 a)
    (hb : regs regX1 = BitVec.zeroExtend 64 b)
    (hc : regs regX2 = BitVec.zeroExtend 64 c)
    (hd : regs regX3 = BitVec.zeroExtend 64 d)
    (hcs : ∀ s ∈ a64CalleeSavedRegs, regs s = init.regs s)
    (hd0 : fetchDecodeA64 a64_chacha20_quarter_round_bytes pc0 =
      some (.addReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))
    (hd1 : fetchDecodeA64 a64_chacha20_quarter_round_bytes (pc0 + 4) =
      some (.andImm ⟨0, by decide⟩ ⟨0, by decide⟩ 0xffffffff#64))
    (hd2 : fetchDecodeA64 a64_chacha20_quarter_round_bytes (pc0 + 8) =
      some (.eorReg ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩))
    (hd3 : fetchDecodeA64 a64_chacha20_quarter_round_bytes (pc0 + 12) =
      some (.lslImm ⟨4, by decide⟩ ⟨3, by decide⟩ r))
    (hd4 : fetchDecodeA64 a64_chacha20_quarter_round_bytes (pc0 + 16) =
      some (.lsrImm ⟨5, by decide⟩ ⟨3, by decide⟩ (32 - r)))
    (hd5 : fetchDecodeA64 a64_chacha20_quarter_round_bytes (pc0 + 20) =
      some (.orrReg ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩))
    (hd6 : fetchDecodeA64 a64_chacha20_quarter_round_bytes (pc0 + 24) =
      some (.andImm ⟨3, by decide⟩ ⟨3, by decide⟩ 0xffffffff#64)) :
    ∃ regs',
      execA64 a64_chacha20_quarter_round_bytes (fuel + 7)
        { regs := regs, sp := init.sp, pc := BitVec.ofNat 64 pc0, flags := A64Flags.zero,
          mem := init.mem, retAddr := init.retAddr, steps := steps, halted := false } =
      execA64 a64_chacha20_quarter_round_bytes fuel
        { regs := regs', sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 28), flags := A64Flags.zero,
          mem := init.mem, retAddr := init.retAddr, steps := steps + 7, halted := false } ∧
      regs' regX0 = BitVec.zeroExtend 64 (a + b) ∧
      regs' regX1 = BitVec.zeroExtend 64 b ∧
      regs' regX2 = BitVec.zeroExtend 64 c ∧
      regs' regX3 = BitVec.zeroExtend 64 (BitVec.rotateLeft (d ^^^ (a + b)) r) ∧
      (∀ s ∈ a64CalleeSavedRegs, regs' s = init.regs s) := by
  let a' := a + b
  let dx := d ^^^ a'
  let d' := BitVec.rotateLeft dx r
  -- 1. add x0, x0, x1
  have hs0 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := regs, sp := init.sp, pc := BitVec.ofNat 64 pc0, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps, halted := false } =
      some { regs := writeRegZ regs ⟨0, by decide⟩ (BitVec.zeroExtend 64 a + BitVec.zeroExtend 64 b),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 4), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 1, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 < 2 ^ 64), hd0, stepInstrA64,
      readRegZ_0, readRegZ_1, ha, hb, bv64_ofNat_add_4]
  rw [execA64_step rfl hs0]
  let r1 := writeRegZ regs ⟨0, by decide⟩ (BitVec.zeroExtend 64 a + BitVec.zeroExtend 64 b)
  have hr1_0 : r1 regX0 = BitVec.zeroExtend 64 a + BitVec.zeroExtend 64 b := writeRegZ_eq (n := 0) (by decide) _
  have hr1_1 : r1 regX1 = BitVec.zeroExtend 64 b := Eq.trans (writeRegZ_ne (n := 0) (by decide) _ regX1 (by decide)) hb
  have hr1_2 : r1 regX2 = BitVec.zeroExtend 64 c := Eq.trans (writeRegZ_ne (n := 0) (by decide) _ regX2 (by decide)) hc
  have hr1_3 : r1 regX3 = BitVec.zeroExtend 64 d := Eq.trans (writeRegZ_ne (n := 0) (by decide) _ regX3 (by decide)) hd
  -- 2. and x0, x0, #0xffffffff
  have hs1 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := r1, sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 4), flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps + 1, halted := false } =
      some { regs := writeRegZ r1 ⟨0, by decide⟩ (BitVec.zeroExtend 64 a'),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 8), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 2, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 + 4 < 2 ^ 64), hd1, stepInstrA64,
      readRegZ_0, hr1_0, bv64_add_mask32, bv64_ofNat_add_4]
    rw [writeRegSp_lt (by decide)]
  rw [execA64_step rfl hs1]
  let r2 := writeRegZ r1 ⟨0, by decide⟩ (BitVec.zeroExtend 64 a')
  have hr2_0 : r2 regX0 = BitVec.zeroExtend 64 a' := writeRegZ_eq (n := 0) (by decide) _
  have hr2_1 : r2 regX1 = BitVec.zeroExtend 64 b := Eq.trans (writeRegZ_ne (n := 0) (by decide) _ regX1 (by decide)) hr1_1
  have hr2_2 : r2 regX2 = BitVec.zeroExtend 64 c := Eq.trans (writeRegZ_ne (n := 0) (by decide) _ regX2 (by decide)) hr1_2
  have hr2_3 : r2 regX3 = BitVec.zeroExtend 64 d := Eq.trans (writeRegZ_ne (n := 0) (by decide) _ regX3 (by decide)) hr1_3
  -- 3. eor x3, x3, x0
  have hs2 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := r2, sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 8), flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps + 2, halted := false } =
      some { regs := writeRegZ r2 ⟨3, by decide⟩ (BitVec.zeroExtend 64 dx),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 12), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 3, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 + 8 < 2 ^ 64), hd2, stepInstrA64,
      readRegZ_3, readRegZ_0, hr2_3, hr2_0, bv64_xor_zext32, bv64_ofNat_add_4]
    rfl
  rw [execA64_step rfl hs2]
  let r3 := writeRegZ r2 ⟨3, by decide⟩ (BitVec.zeroExtend 64 dx)
  have hr3_0 : r3 regX0 = BitVec.zeroExtend 64 a' := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX0 (by decide)) hr2_0
  have hr3_1 : r3 regX1 = BitVec.zeroExtend 64 b := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX1 (by decide)) hr2_1
  have hr3_2 : r3 regX2 = BitVec.zeroExtend 64 c := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX2 (by decide)) hr2_2
  have hr3_3 : r3 regX3 = BitVec.zeroExtend 64 dx := writeRegZ_eq (n := 3) (by decide) _
  -- 4. lsl x4, x3, #r
  have hrmod : r % 64 = r := Nat.mod_eq_of_lt (by omega)
  have h32rmod : (32 - r) % 64 = 32 - r := Nat.mod_eq_of_lt (by omega)
  have hs3 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := r3, sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 12), flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps + 3, halted := false } =
      some { regs := writeRegZ r3 ⟨4, by decide⟩ (BitVec.zeroExtend 64 dx <<< r),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 16), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 4, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 + 12 < 2 ^ 64), hd3, stepInstrA64,
      readRegZ_3, hr3_3, hrmod, bv64_ofNat_add_4]
  rw [execA64_step rfl hs3]
  let r4 := writeRegZ r3 ⟨4, by decide⟩ (BitVec.zeroExtend 64 dx <<< r)
  have hr4_0 : r4 regX0 = BitVec.zeroExtend 64 a' := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX0 (by decide)) hr3_0
  have hr4_1 : r4 regX1 = BitVec.zeroExtend 64 b := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX1 (by decide)) hr3_1
  have hr4_2 : r4 regX2 = BitVec.zeroExtend 64 c := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX2 (by decide)) hr3_2
  have hr4_3 : r4 regX3 = BitVec.zeroExtend 64 dx := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX3 (by decide)) hr3_3
  have hr4_4 : r4 regX4 = BitVec.zeroExtend 64 dx <<< r := writeRegZ_eq (n := 4) (by decide) _
  -- 5. lsr x5, x3, #(32 - r)
  have hs4 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := r4, sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 16), flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps + 4, halted := false } =
      some { regs := writeRegZ r4 ⟨5, by decide⟩ (BitVec.zeroExtend 64 dx >>> (32 - r)),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 20), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 5, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 + 16 < 2 ^ 64), hd4, stepInstrA64,
      readRegZ_3, hr4_3, h32rmod, bv64_ofNat_add_4]
  rw [execA64_step rfl hs4]
  let r5 := writeRegZ r4 ⟨5, by decide⟩ (BitVec.zeroExtend 64 dx >>> (32 - r))
  have hr5_0 : r5 regX0 = BitVec.zeroExtend 64 a' := Eq.trans (writeRegZ_ne (n := 5) (by decide) _ regX0 (by decide)) hr4_0
  have hr5_1 : r5 regX1 = BitVec.zeroExtend 64 b := Eq.trans (writeRegZ_ne (n := 5) (by decide) _ regX1 (by decide)) hr4_1
  have hr5_2 : r5 regX2 = BitVec.zeroExtend 64 c := Eq.trans (writeRegZ_ne (n := 5) (by decide) _ regX2 (by decide)) hr4_2
  have hr5_4 : r5 regX4 = BitVec.zeroExtend 64 dx <<< r := Eq.trans (writeRegZ_ne (n := 5) (by decide) _ regX4 (by decide)) hr4_4
  have hr5_5 : r5 regX5 = BitVec.zeroExtend 64 dx >>> (32 - r) := writeRegZ_eq (n := 5) (by decide) _
  -- 6. orr x3, x4, x5
  have hs5 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := r5, sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 20), flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps + 5, halted := false } =
      some { regs := writeRegZ r5 ⟨3, by decide⟩
                ((BitVec.zeroExtend 64 dx <<< r) ||| (BitVec.zeroExtend 64 dx >>> (32 - r))),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 24), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 6, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 + 20 < 2 ^ 64), hd5, stepInstrA64,
      readRegZ_4, readRegZ_5, hr5_4, hr5_5, bv64_ofNat_add_4]
  rw [execA64_step rfl hs5]
  let r6 := writeRegZ r5 ⟨3, by decide⟩
    ((BitVec.zeroExtend 64 dx <<< r) ||| (BitVec.zeroExtend 64 dx >>> (32 - r)))
  have hr6_0 : r6 regX0 = BitVec.zeroExtend 64 a' := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX0 (by decide)) hr5_0
  have hr6_1 : r6 regX1 = BitVec.zeroExtend 64 b := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX1 (by decide)) hr5_1
  have hr6_2 : r6 regX2 = BitVec.zeroExtend 64 c := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX2 (by decide)) hr5_2
  have hr6_3 : r6 regX3 = (BitVec.zeroExtend 64 dx <<< r) ||| (BitVec.zeroExtend 64 dx >>> (32 - r)) :=
    writeRegZ_eq (n := 3) (by decide) _
  -- 7. and x3, x3, #0xffffffff
  have hs6 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := r6, sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 24), flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps + 6, halted := false } =
      some { regs := writeRegZ r6 ⟨3, by decide⟩ (BitVec.zeroExtend 64 d'),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 28), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 7, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 + 24 < 2 ^ 64), hd6, stepInstrA64,
      readRegZ_3, hr6_3, bv64_rotl32 dx r hr1 hr2, bv64_ofNat_add_4]
    rw [writeRegSp_lt (by decide)]
  rw [execA64_step rfl hs6]
  let r7 := writeRegZ r6 ⟨3, by decide⟩ (BitVec.zeroExtend 64 d')
  have hcs1 : ∀ s ∈ a64CalleeSavedRegs, r1 s = init.regs s := cs_writeZ hcs  0 (by decide) _
  have hcs2 : ∀ s ∈ a64CalleeSavedRegs, r2 s = init.regs s := cs_writeZ hcs1 0 (by decide) _
  have hcs3 : ∀ s ∈ a64CalleeSavedRegs, r3 s = init.regs s := cs_writeZ hcs2 3 (by decide) _
  have hcs4 : ∀ s ∈ a64CalleeSavedRegs, r4 s = init.regs s := cs_writeZ hcs3 4 (by decide) _
  have hcs5 : ∀ s ∈ a64CalleeSavedRegs, r5 s = init.regs s := cs_writeZ hcs4 5 (by decide) _
  have hcs6 : ∀ s ∈ a64CalleeSavedRegs, r6 s = init.regs s := cs_writeZ hcs5 3 (by decide) _
  have hcs7 : ∀ s ∈ a64CalleeSavedRegs, r7 s = init.regs s := cs_writeZ hcs6 3 (by decide) _
  exact ⟨r7, rfl,
    Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX0 (by decide)) hr6_0,
    Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX1 (by decide)) hr6_1,
    Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX2 (by decide)) hr6_2,
    writeRegZ_eq (n := 3) (by decide) _,
    hcs7⟩

/-- Factored 7-step ChaCha20 micro-round lemma for `c += d; b ^= c; b <<<= r` (`x2, x3, x1`). -/
private theorem qr_micro_231
    (init : A64AbiInit) (regs : A64RegFile) (pc0 r steps fuel : Nat)
    (hpc : pc0 + 28 < 2 ^ 64) (hr1 : 1 ≤ r) (hr2 : r ≤ 31)
    (a b c d : BitVec 32)
    (ha : regs regX0 = BitVec.zeroExtend 64 a)
    (hb : regs regX1 = BitVec.zeroExtend 64 b)
    (hc : regs regX2 = BitVec.zeroExtend 64 c)
    (hd : regs regX3 = BitVec.zeroExtend 64 d)
    (hcs : ∀ s ∈ a64CalleeSavedRegs, regs s = init.regs s)
    (hd0 : fetchDecodeA64 a64_chacha20_quarter_round_bytes pc0 =
      some (.addReg ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩))
    (hd1 : fetchDecodeA64 a64_chacha20_quarter_round_bytes (pc0 + 4) =
      some (.andImm ⟨2, by decide⟩ ⟨2, by decide⟩ 0xffffffff#64))
    (hd2 : fetchDecodeA64 a64_chacha20_quarter_round_bytes (pc0 + 8) =
      some (.eorReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))
    (hd3 : fetchDecodeA64 a64_chacha20_quarter_round_bytes (pc0 + 12) =
      some (.lslImm ⟨4, by decide⟩ ⟨1, by decide⟩ r))
    (hd4 : fetchDecodeA64 a64_chacha20_quarter_round_bytes (pc0 + 16) =
      some (.lsrImm ⟨5, by decide⟩ ⟨1, by decide⟩ (32 - r)))
    (hd5 : fetchDecodeA64 a64_chacha20_quarter_round_bytes (pc0 + 20) =
      some (.orrReg ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩))
    (hd6 : fetchDecodeA64 a64_chacha20_quarter_round_bytes (pc0 + 24) =
      some (.andImm ⟨1, by decide⟩ ⟨1, by decide⟩ 0xffffffff#64)) :
    ∃ regs',
      execA64 a64_chacha20_quarter_round_bytes (fuel + 7)
        { regs := regs, sp := init.sp, pc := BitVec.ofNat 64 pc0, flags := A64Flags.zero,
          mem := init.mem, retAddr := init.retAddr, steps := steps, halted := false } =
      execA64 a64_chacha20_quarter_round_bytes fuel
        { regs := regs', sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 28), flags := A64Flags.zero,
          mem := init.mem, retAddr := init.retAddr, steps := steps + 7, halted := false } ∧
      regs' regX0 = BitVec.zeroExtend 64 a ∧
      regs' regX1 = BitVec.zeroExtend 64 (BitVec.rotateLeft (b ^^^ (c + d)) r) ∧
      regs' regX2 = BitVec.zeroExtend 64 (c + d) ∧
      regs' regX3 = BitVec.zeroExtend 64 d ∧
      (∀ s ∈ a64CalleeSavedRegs, regs' s = init.regs s) := by
  let c' := c + d
  let bx := b ^^^ c'
  let b' := BitVec.rotateLeft bx r
  -- 1. add x2, x2, x3
  have hs0 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := regs, sp := init.sp, pc := BitVec.ofNat 64 pc0, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps, halted := false } =
      some { regs := writeRegZ regs ⟨2, by decide⟩ (BitVec.zeroExtend 64 c + BitVec.zeroExtend 64 d),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 4), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 1, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 < 2 ^ 64), hd0, stepInstrA64,
      readRegZ_2, readRegZ_3, hc, hd, bv64_ofNat_add_4]
  rw [execA64_step rfl hs0]
  let r1 := writeRegZ regs ⟨2, by decide⟩ (BitVec.zeroExtend 64 c + BitVec.zeroExtend 64 d)
  have hr1_0 : r1 regX0 = BitVec.zeroExtend 64 a := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX0 (by decide)) ha
  have hr1_1 : r1 regX1 = BitVec.zeroExtend 64 b := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX1 (by decide)) hb
  have hr1_2 : r1 regX2 = BitVec.zeroExtend 64 c + BitVec.zeroExtend 64 d := writeRegZ_eq (n := 2) (by decide) _
  have hr1_3 : r1 regX3 = BitVec.zeroExtend 64 d := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX3 (by decide)) hd
  -- 2. and x2, x2, #0xffffffff
  have hs1 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := r1, sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 4), flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps + 1, halted := false } =
      some { regs := writeRegZ r1 ⟨2, by decide⟩ (BitVec.zeroExtend 64 c'),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 8), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 2, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 + 4 < 2 ^ 64), hd1, stepInstrA64,
      readRegZ_2, hr1_2, bv64_add_mask32, bv64_ofNat_add_4]
    rw [writeRegSp_lt (by decide)]
  rw [execA64_step rfl hs1]
  let r2 := writeRegZ r1 ⟨2, by decide⟩ (BitVec.zeroExtend 64 c')
  have hr2_0 : r2 regX0 = BitVec.zeroExtend 64 a := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX0 (by decide)) hr1_0
  have hr2_1 : r2 regX1 = BitVec.zeroExtend 64 b := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX1 (by decide)) hr1_1
  have hr2_2 : r2 regX2 = BitVec.zeroExtend 64 c' := writeRegZ_eq (n := 2) (by decide) _
  have hr2_3 : r2 regX3 = BitVec.zeroExtend 64 d := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX3 (by decide)) hr1_3
  -- 3. eor x1, x1, x2
  have hs2 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := r2, sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 8), flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps + 2, halted := false } =
      some { regs := writeRegZ r2 ⟨1, by decide⟩ (BitVec.zeroExtend 64 bx),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 12), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 3, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 + 8 < 2 ^ 64), hd2, stepInstrA64,
      readRegZ_1, readRegZ_2, hr2_1, hr2_2, bv64_xor_zext32, bv64_ofNat_add_4]
    rfl
  rw [execA64_step rfl hs2]
  let r3 := writeRegZ r2 ⟨1, by decide⟩ (BitVec.zeroExtend 64 bx)
  have hr3_0 : r3 regX0 = BitVec.zeroExtend 64 a := Eq.trans (writeRegZ_ne (n := 1) (by decide) _ regX0 (by decide)) hr2_0
  have hr3_1 : r3 regX1 = BitVec.zeroExtend 64 bx := writeRegZ_eq (n := 1) (by decide) _
  have hr3_2 : r3 regX2 = BitVec.zeroExtend 64 c' := Eq.trans (writeRegZ_ne (n := 1) (by decide) _ regX2 (by decide)) hr2_2
  have hr3_3 : r3 regX3 = BitVec.zeroExtend 64 d := Eq.trans (writeRegZ_ne (n := 1) (by decide) _ regX3 (by decide)) hr2_3
  -- 4. lsl x4, x1, #r
  have hrmod : r % 64 = r := Nat.mod_eq_of_lt (by omega)
  have h32rmod : (32 - r) % 64 = 32 - r := Nat.mod_eq_of_lt (by omega)
  have hs3 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := r3, sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 12), flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps + 3, halted := false } =
      some { regs := writeRegZ r3 ⟨4, by decide⟩ (BitVec.zeroExtend 64 bx <<< r),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 16), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 4, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 + 12 < 2 ^ 64), hd3, stepInstrA64,
      readRegZ_1, hr3_1, hrmod, bv64_ofNat_add_4]
  rw [execA64_step rfl hs3]
  let r4 := writeRegZ r3 ⟨4, by decide⟩ (BitVec.zeroExtend 64 bx <<< r)
  have hr4_0 : r4 regX0 = BitVec.zeroExtend 64 a := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX0 (by decide)) hr3_0
  have hr4_1 : r4 regX1 = BitVec.zeroExtend 64 bx := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX1 (by decide)) hr3_1
  have hr4_2 : r4 regX2 = BitVec.zeroExtend 64 c' := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX2 (by decide)) hr3_2
  have hr4_3 : r4 regX3 = BitVec.zeroExtend 64 d := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX3 (by decide)) hr3_3
  have hr4_4 : r4 regX4 = BitVec.zeroExtend 64 bx <<< r := writeRegZ_eq (n := 4) (by decide) _
  -- 5. lsr x5, x1, #(32 - r)
  have hs4 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := r4, sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 16), flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps + 4, halted := false } =
      some { regs := writeRegZ r4 ⟨5, by decide⟩ (BitVec.zeroExtend 64 bx >>> (32 - r)),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 20), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 5, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 + 16 < 2 ^ 64), hd4, stepInstrA64,
      readRegZ_1, hr4_1, h32rmod, bv64_ofNat_add_4]
  rw [execA64_step rfl hs4]
  let r5 := writeRegZ r4 ⟨5, by decide⟩ (BitVec.zeroExtend 64 bx >>> (32 - r))
  have hr5_0 : r5 regX0 = BitVec.zeroExtend 64 a := Eq.trans (writeRegZ_ne (n := 5) (by decide) _ regX0 (by decide)) hr4_0
  have hr5_2 : r5 regX2 = BitVec.zeroExtend 64 c' := Eq.trans (writeRegZ_ne (n := 5) (by decide) _ regX2 (by decide)) hr4_2
  have hr5_3 : r5 regX3 = BitVec.zeroExtend 64 d := Eq.trans (writeRegZ_ne (n := 5) (by decide) _ regX3 (by decide)) hr4_3
  have hr5_4 : r5 regX4 = BitVec.zeroExtend 64 bx <<< r := Eq.trans (writeRegZ_ne (n := 5) (by decide) _ regX4 (by decide)) hr4_4
  have hr5_5 : r5 regX5 = BitVec.zeroExtend 64 bx >>> (32 - r) := writeRegZ_eq (n := 5) (by decide) _
  -- 6. orr x1, x4, x5
  have hs5 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := r5, sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 20), flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps + 5, halted := false } =
      some { regs := writeRegZ r5 ⟨1, by decide⟩
                ((BitVec.zeroExtend 64 bx <<< r) ||| (BitVec.zeroExtend 64 bx >>> (32 - r))),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 24), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 6, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 + 20 < 2 ^ 64), hd5, stepInstrA64,
      readRegZ_4, readRegZ_5, hr5_4, hr5_5, bv64_ofNat_add_4]
  rw [execA64_step rfl hs5]
  let r6 := writeRegZ r5 ⟨1, by decide⟩
    ((BitVec.zeroExtend 64 bx <<< r) ||| (BitVec.zeroExtend 64 bx >>> (32 - r)))
  have hr6_0 : r6 regX0 = BitVec.zeroExtend 64 a := Eq.trans (writeRegZ_ne (n := 1) (by decide) _ regX0 (by decide)) hr5_0
  have hr6_1 : r6 regX1 = (BitVec.zeroExtend 64 bx <<< r) ||| (BitVec.zeroExtend 64 bx >>> (32 - r)) :=
    writeRegZ_eq (n := 1) (by decide) _
  have hr6_2 : r6 regX2 = BitVec.zeroExtend 64 c' := Eq.trans (writeRegZ_ne (n := 1) (by decide) _ regX2 (by decide)) hr5_2
  have hr6_3 : r6 regX3 = BitVec.zeroExtend 64 d := Eq.trans (writeRegZ_ne (n := 1) (by decide) _ regX3 (by decide)) hr5_3
  -- 7. and x1, x1, #0xffffffff
  have hs6 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := r6, sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 24), flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := steps + 6, halted := false } =
      some { regs := writeRegZ r6 ⟨1, by decide⟩ (BitVec.zeroExtend 64 b'),
             sp := init.sp, pc := BitVec.ofNat 64 (pc0 + 28), flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 7, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      bv64_ofNat_toNat_lt (by omega : pc0 + 24 < 2 ^ 64), hd6, stepInstrA64,
      readRegZ_1, hr6_1, bv64_rotl32 bx r hr1 hr2, bv64_ofNat_add_4]
    rw [writeRegSp_lt (by decide)]
  rw [execA64_step rfl hs6]
  let r7 := writeRegZ r6 ⟨1, by decide⟩ (BitVec.zeroExtend 64 b')
  have hcs1 : ∀ s ∈ a64CalleeSavedRegs, r1 s = init.regs s := cs_writeZ hcs  2 (by decide) _
  have hcs2 : ∀ s ∈ a64CalleeSavedRegs, r2 s = init.regs s := cs_writeZ hcs1 2 (by decide) _
  have hcs3 : ∀ s ∈ a64CalleeSavedRegs, r3 s = init.regs s := cs_writeZ hcs2 1 (by decide) _
  have hcs4 : ∀ s ∈ a64CalleeSavedRegs, r4 s = init.regs s := cs_writeZ hcs3 4 (by decide) _
  have hcs5 : ∀ s ∈ a64CalleeSavedRegs, r5 s = init.regs s := cs_writeZ hcs4 5 (by decide) _
  have hcs6 : ∀ s ∈ a64CalleeSavedRegs, r6 s = init.regs s := cs_writeZ hcs5 1 (by decide) _
  have hcs7 : ∀ s ∈ a64CalleeSavedRegs, r7 s = init.regs s := cs_writeZ hcs6 1 (by decide) _
  exact ⟨r7, rfl,
    Eq.trans (writeRegZ_ne (n := 1) (by decide) _ regX0 (by decide)) hr6_0,
    writeRegZ_eq (n := 1) (by decide) _,
    Eq.trans (writeRegZ_ne (n := 1) (by decide) _ regX2 (by decide)) hr6_2,
    Eq.trans (writeRegZ_ne (n := 1) (by decide) _ regX3 (by decide)) hr6_3,
    hcs7⟩

/-- End-to-end pure Lean 4.35 refinement proof for `a64_chacha20_quarter_round` directly on its
    33 emitted ARM64 machine words (`132` bytes):
    - Exact RFC 8439 §2.1 quarter-round outputs `(a', b', c', d')` in `(x0, x1, x2, x3)` modulo `2^32`
    - Exact constant step count (`33`, zero branches / data-independent control flow)
    - Read-only memory invariance (`post.mem = init.mem`)
    - Strict AAPCS64 callee-saved preservation (`x19..x30`, `sp`). -/
theorem a64_chacha20_quarter_round_sound (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 33 ≤ fuel) :
    let a0 := BitVec.truncate 32 (init.regs regX0)
    let b0 := BitVec.truncate 32 (init.regs regX1)
    let c0 := BitVec.truncate 32 (init.regs regX2)
    let d0 := BitVec.truncate 32 (init.regs regX3)
    let (a', b', c', d') := chacha20QuarterRoundSpec a0 b0 c0 d0
    ∃ post,
      execA64Abi a64_chacha20_quarter_round_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = BitVec.zeroExtend 64 a' ∧
      post.regs regX1 = BitVec.zeroExtend 64 b' ∧
      post.regs regX2 = BitVec.zeroExtend 64 c' ∧
      post.regs regX3 = BitVec.zeroExtend 64 d' ∧
      post.steps = 33 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post := by
  intro a0 b0 c0 d0
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 33 := ⟨fuel - 33, by omega⟩
  unfold execA64Abi initA64State
  -- Prologue masking (4 steps): normalize x0..x3 to canonical 32-bit zero-extended words
  have hs0 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := init.regs, sp := init.sp, pc := 0#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 0, halted := false } =
      some { regs := writeRegZ init.regs ⟨0, by decide⟩ (BitVec.zeroExtend 64 a0),
             sp := init.sp, pc := 4#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod,
      qr_dec_0, stepInstrA64, readRegZ_0, bv64_and_mask32]
    rw [writeRegSp_lt (by decide)]
    rfl
  rw [execA64_step rfl hs0]
  let m1 := writeRegZ init.regs ⟨0, by decide⟩ (BitVec.zeroExtend 64 a0)
  have hm1_0 : m1 regX0 = BitVec.zeroExtend 64 a0 := writeRegZ_eq (n := 0) (by decide) _
  have hm1_1 : m1 regX1 = init.regs regX1 := writeRegZ_ne (n := 0) (by decide) _ regX1 (by decide)
  have hm1_2 : m1 regX2 = init.regs regX2 := writeRegZ_ne (n := 0) (by decide) _ regX2 (by decide)
  have hm1_3 : m1 regX3 = init.regs regX3 := writeRegZ_ne (n := 0) (by decide) _ regX3 (by decide)
  have hs1 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := m1, sp := init.sp, pc := 4#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } =
      some { regs := writeRegZ m1 ⟨1, by decide⟩ (BitVec.zeroExtend 64 b0),
             sp := init.sp, pc := 8#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (4#64 : BitVec 64).toNat = 4 by rfl, qr_dec_4, stepInstrA64, readRegZ_1, hm1_1,
      bv64_and_mask32]
    rw [writeRegSp_lt (by decide)]
    rfl
  rw [execA64_step rfl hs1]
  let m2 := writeRegZ m1 ⟨1, by decide⟩ (BitVec.zeroExtend 64 b0)
  have hm2_0 : m2 regX0 = BitVec.zeroExtend 64 a0 := Eq.trans (writeRegZ_ne (n := 1) (by decide) _ regX0 (by decide)) hm1_0
  have hm2_1 : m2 regX1 = BitVec.zeroExtend 64 b0 := writeRegZ_eq (n := 1) (by decide) _
  have hm2_2 : m2 regX2 = init.regs regX2 := Eq.trans (writeRegZ_ne (n := 1) (by decide) _ regX2 (by decide)) hm1_2
  have hm2_3 : m2 regX3 = init.regs regX3 := Eq.trans (writeRegZ_ne (n := 1) (by decide) _ regX3 (by decide)) hm1_3
  have hs2 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := m2, sp := init.sp, pc := 8#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } =
      some { regs := writeRegZ m2 ⟨2, by decide⟩ (BitVec.zeroExtend 64 c0),
             sp := init.sp, pc := 12#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (8#64 : BitVec 64).toNat = 8 by rfl, qr_dec_8, stepInstrA64, readRegZ_2, hm2_2,
      bv64_and_mask32]
    rw [writeRegSp_lt (by decide)]
    rfl
  rw [execA64_step rfl hs2]
  let m3 := writeRegZ m2 ⟨2, by decide⟩ (BitVec.zeroExtend 64 c0)
  have hm3_0 : m3 regX0 = BitVec.zeroExtend 64 a0 := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX0 (by decide)) hm2_0
  have hm3_1 : m3 regX1 = BitVec.zeroExtend 64 b0 := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX1 (by decide)) hm2_1
  have hm3_2 : m3 regX2 = BitVec.zeroExtend 64 c0 := writeRegZ_eq (n := 2) (by decide) _
  have hm3_3 : m3 regX3 = init.regs regX3 := Eq.trans (writeRegZ_ne (n := 2) (by decide) _ regX3 (by decide)) hm2_3
  have hs3 : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := m3, sp := init.sp, pc := 12#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false } =
      some { regs := writeRegZ m3 ⟨3, by decide⟩ (BitVec.zeroExtend 64 d0),
             sp := init.sp, pc := 16#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 4, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (12#64 : BitVec 64).toNat = 12 by rfl, qr_dec_12, stepInstrA64, readRegZ_3, hm3_3,
      bv64_and_mask32]
    rw [writeRegSp_lt (by decide)]
    rfl
  rw [execA64_step rfl hs3]
  let m4 := writeRegZ m3 ⟨3, by decide⟩ (BitVec.zeroExtend 64 d0)
  have hm4_0 : m4 regX0 = BitVec.zeroExtend 64 a0 := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX0 (by decide)) hm3_0
  have hm4_1 : m4 regX1 = BitVec.zeroExtend 64 b0 := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX1 (by decide)) hm3_1
  have hm4_2 : m4 regX2 = BitVec.zeroExtend 64 c0 := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX2 (by decide)) hm3_2
  have hm4_3 : m4 regX3 = BitVec.zeroExtend 64 d0 := writeRegZ_eq (n := 3) (by decide) _
  have hcs1 : ∀ s ∈ a64CalleeSavedRegs, m1 s = init.regs s := cs_writeZ (fun _ _ => rfl) 0 (by decide) _
  have hcs2 : ∀ s ∈ a64CalleeSavedRegs, m2 s = init.regs s := cs_writeZ hcs1 1 (by decide) _
  have hcs3 : ∀ s ∈ a64CalleeSavedRegs, m3 s = init.regs s := cs_writeZ hcs2 2 (by decide) _
  have hcs4 : ∀ s ∈ a64CalleeSavedRegs, m4 s = init.regs s := cs_writeZ hcs3 3 (by decide) _
  -- Micro-step 1 (0x10..0x2c): a1 = a0 + b0; d1 = rotl32(d0 ^ a1, 16)
  obtain ⟨q1, hq1_ex, hq1_0, hq1_1, hq1_2, hq1_3, hcs_q1⟩ :=
    qr_micro_013 init m4 16 16 4 (k + 22) (by decide) (by decide) (by decide)
      a0 b0 c0 d0 hm4_0 hm4_1 hm4_2 hm4_3 hcs4
      qr_dec_16 qr_dec_20 qr_dec_24 qr_dec_28 qr_dec_32 qr_dec_36 qr_dec_40
  have hstep1 : k + 29 = (k + 22) + 7 := by omega
  rw [hstep1, hq1_ex]
  -- Micro-step 2 (0x2c..0x48): c1 = c0 + d1; b1 = rotl32(b0 ^ c1, 12)
  obtain ⟨q2, hq2_ex, hq2_0, hq2_1, hq2_2, hq2_3, hcs_q2⟩ :=
    qr_micro_231 init q1 44 12 11 (k + 15) (by decide) (by decide) (by decide)
      (a0 + b0) b0 c0 (BitVec.rotateLeft (d0 ^^^ (a0 + b0)) 16)
      hq1_0 hq1_1 hq1_2 hq1_3 hcs_q1
      qr_dec_44 qr_dec_48 qr_dec_52 qr_dec_56 qr_dec_60 qr_dec_64 qr_dec_68
  have hstep2 : k + 22 = (k + 15) + 7 := by omega
  rw [hstep2, hq2_ex]
  -- Micro-step 3 (0x48..0x64): a2 = a1 + b1; d2 = rotl32(d1 ^ a2, 8)
  obtain ⟨q3, hq3_ex, hq3_0, hq3_1, hq3_2, hq3_3, hcs_q3⟩ :=
    qr_micro_013 init q2 72 8 18 (k + 8) (by decide) (by decide) (by decide)
      (a0 + b0)
      (BitVec.rotateLeft (b0 ^^^ (c0 + BitVec.rotateLeft (d0 ^^^ (a0 + b0)) 16)) 12)
      (c0 + BitVec.rotateLeft (d0 ^^^ (a0 + b0)) 16)
      (BitVec.rotateLeft (d0 ^^^ (a0 + b0)) 16)
      hq2_0 hq2_1 hq2_2 hq2_3 hcs_q2
      qr_dec_72 qr_dec_76 qr_dec_80 qr_dec_84 qr_dec_88 qr_dec_92 qr_dec_96
  have hstep3 : k + 15 = (k + 8) + 7 := by omega
  rw [hstep3, hq3_ex]
  -- Micro-step 4 (0x64..0x80): c2 = c1 + d2; b2 = rotl32(b1 ^ c2, 7)
  obtain ⟨q4, hq4_ex, hq4_0, hq4_1, hq4_2, hq4_3, hcs_q4⟩ :=
    qr_micro_231 init q3 100 7 25 (k + 1) (by decide) (by decide) (by decide)
      _ _ _ _ hq3_0 hq3_1 hq3_2 hq3_3 hcs_q3
      qr_dec_100 qr_dec_104 qr_dec_108 qr_dec_112 qr_dec_116 qr_dec_120 qr_dec_124
  have hstep4 : k + 8 = (k + 1) + 7 := by omega
  rw [hstep4, hq4_ex]
  -- Final step 33 (0x80): ret
  have hq4_lr : q4 regLr = init.retAddr := by
    rw [hcs_q4 regLr (by simp [a64CalleeSavedRegs, regLr])]
    exact hpre
  have hs_ret : stepOneA64 a64_chacha20_quarter_round_bytes
      { regs := q4, sp := init.sp, pc := BitVec.ofNat 64 128, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 32, halted := false } =
      some { regs := q4, sp := init.sp, pc := init.retAddr, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 33, halted := true } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (BitVec.ofNat 64 128).toNat = 128 by rfl, qr_dec_128, stepInstrA64,
      readRegZ_30, hq4_lr, decide_true]
  rw [execA64_step rfl hs_ret, execA64_halted rfl]
  exact ⟨_, rfl, rfl, hq4_0, hq4_1, hq4_2, hq4_3, rfl, rfl, ⟨hcs_q4, rfl⟩⟩

/-! ## 5. Fail-Closed Negative Controls -/

/-- Negative control 1: 1-bit opcode flip in `a64_fnv1a_step_u64` (`ret` bit 31 flipped
    `0xd65f03c0 -> 0x565f03c0`) is rejected fail-closed (`validateA64Words = false`). -/
theorem a64_fnv1a_tamper_1bit_rejected :
    validateA64Words (a64_fnv1a_step_u64_words.set 13 0x565f03c0) = false := rfl

/-- Negative control 2: 1-bit opcode flip in `a64_chacha20_quarter_round` (`ret` bit 31 flipped
    `0xd65f03c0 -> 0x565f03c0`) is rejected fail-closed (`validateA64Words = false`). -/
theorem a64_chacha20_tamper_1bit_rejected :
    validateA64Words (a64_chacha20_quarter_round_words.set 32 0x565f03c0) = false := rfl

/-- Negative control 3: clobbering AAPCS64 callee-saved `x19` (`add x19, x0, x1` = `0x8b010013`)
    is rejected fail-closed (`validateA64Words = false`). -/
theorem a64_callee_saved_x19_clobber_rejected :
    validateA64Words [0x8b010013, 0xd65f03c0] = false := rfl

/-- Negative control 4 (P1-27a): legacy 8-byte `ldr x1, [x1, #0]` (`0xf9400021`) FAULTS (`none`)
    when only 1 byte at `ptr` is readable (`[ptr+1 .. ptr+7]` hits a `PROT_NONE` guard page),
    whereas `a64_fnv1a_step_u64_bytes` (`ldrb w1, [x1, #0]`, `0x39400021`) succeeds under
    `a64_fnv1a_step_u64_sound_auth`! -/
theorem a64_fnv1a_legacy_ldr64_faults_on_1byte_guard (init : A64AbiInit) :
    let ptr := init.regs regX1
    let auth1 : MemAuth := { canRead := fun a => a == ptr, canWrite := fun _ => false }
    stepOneA64Auth auth1 (wordsToLeBytes [0xf9400021]) (initA64State init) = none := by
  intro ptr auth1
  have hdec : fetchDecodeA64 (wordsToLeBytes [0xf9400021]) 0 =
      some (.ldrU64 ⟨1, by decide⟩ ⟨1, by decide⟩ 0#12) := rfl
  have hzero : ptr + (BitVec.zeroExtend 64 0#12 <<< 3) = ptr := by
    rw [show (BitVec.zeroExtend 64 0#12 <<< 3 : BitVec 64) = 0#64 by rfl, BitVec.add_zero]
  have hne7 : ((ptr + 7#64) == ptr) = false := by
    apply beq_false_of_ne
    intro h
    have h7 : (ptr + 7#64).toNat = ptr.toNat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h7
    have hlt := ptr.isLt
    omega
  have hcr : canReadRangeBool auth1 ptr 8 = false := by
    simp [canReadRangeBool, auth1, hne7]
  simp only [stepOneA64Auth, initA64State, Bool.false_eq_true, ↓reduceIte,
    BitVec.toNat_ofNat, Nat.zero_mod, hdec, stepInstrA64Auth, readRegSp_1,
    show init.regs regX1 = ptr from rfl, hzero, hcr]

/-! ## 6. Complete `execA64AbiAuth` + Guard-Page-Safe `MemAuth` Proofs for ALL 5 ARM64 Kernels (`[P1-27a]`) -/

/-- Strict `PROT_NONE` memory authority denying EVERY read and write across the entire 64-bit
    address space (0 readable bytes, 0 writable bytes). -/
def a64MemAuthDenyAll : MemAuth :=
  { canRead := fun _ => false, canWrite := fun _ => false }

/-- Zero-length `MemReadableRange` / `MemWritableRange` trivially holds for ANY `MemAuth`
    (including `a64MemAuthDenyAll` where every page is `PROT_NONE`). -/
theorem memReadableRange_zero (auth : MemAuth) (base : BitVec 64) :
    MemReadableRange auth base 0 :=
  fun _ hk => absurd hk (Nat.not_lt_zero _)

theorem memWritableRange_zero (auth : MemAuth) (base : BitVec 64) :
    MemWritableRange auth base 0 :=
  fun _ hk => absurd hk (Nat.not_lt_zero _)

/-- Returns `true` iff a decoded ARM64 instruction performs ZERO memory reads or writes
    (neither `.ldrbU8`, `.ldrU64`, nor `.strU64`). -/
def instrNoMem : A64Instr → Bool
  | .ldrbU8 _ _ _ => false
  | .ldrU64 _ _ _ => false
  | .strU64 _ _ _ => false
  | _ => true

/-- Semantic zero-memory-access property over raw ARM64 machine bytes. -/
def bytesNoMem (bytes : List UInt8) : Prop :=
  ∀ (off : Nat) (instr : A64Instr),
    fetchDecodeA64 bytes off = some instr → instrNoMem instr = true

/-- Executable static check verifying that every 4-byte aligned instruction in `bytes`
    performs ZERO memory accesses. -/
def checkBytesNoMemB (bytes : List UInt8) : Bool :=
  (List.range (bytes.length / 4)).all fun idx =>
    match fetchDecodeA64 bytes (idx * 4) with
    | some instr => instrNoMem instr
    | none => true

private theorem stepInstrA64Auth_eq_of_noMem (auth : MemAuth) (st : A64State) (instr : A64Instr)
    (hnm : instrNoMem instr = true) :
    stepInstrA64Auth auth st instr = stepInstrA64 st instr := by
  cases instr <;> simp [instrNoMem, stepInstrA64Auth] at hnm ⊢

private theorem fetchDecodeA64_some_idx {bytes : List UInt8} {off : Nat} {instr : A64Instr}
    (hdec : fetchDecodeA64 bytes off = some instr) :
    off % 4 = 0 ∧ off / 4 < bytes.length / 4 ∧ (off / 4) * 4 = off := by
  unfold fetchDecodeA64 fetchWord32Le at hdec
  by_cases hmod : off % 4 = 0
  · simp only [hmod, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hdec
    cases h0 : bytes[off]? with
    | none => simp [h0] at hdec
    | some b0 =>
      cases h1 : bytes[off + 1]? with
      | none => simp [h0, h1] at hdec
      | some b1 =>
        cases h2 : bytes[off + 2]? with
        | none => simp [h0, h1, h2] at hdec
        | some b2 =>
          cases h3 : bytes[off + 3]? with
          | none => simp [h0, h1, h2, h3] at hdec
          | some b3 =>
            have hlt : off + 3 < bytes.length :=
              match Nat.lt_or_ge (off + 3) bytes.length with
              | .inl h => h
              | .inr hge => by
                have hnone : bytes[off + 3]? = none := List.getElem?_eq_none hge
                rw [hnone] at h3
                cases h3
            exact ⟨hmod, by omega, by omega⟩
  · have hbne : (off % 4 != 0) = true := bne_iff_ne.mpr hmod
    simp [hbne] at hdec

private theorem bytesNoMem_of_checkBytesNoMemB {bytes : List UInt8}
    (hcheck : checkBytesNoMemB bytes = true) :
    bytesNoMem bytes := by
  intro off instr hdec
  obtain ⟨_, hidxLt, hmul⟩ := fetchDecodeA64_some_idx hdec
  have hall := List.all_eq_true.mp hcheck (off / 4) (List.mem_range.mpr hidxLt)
  rw [hmul, hdec] at hall
  exact hall

private theorem stepOneA64Auth_eq_of_bytesNoMem (auth : MemAuth) (bytes : List UInt8)
    (hnm : bytesNoMem bytes) (st : A64State) :
    stepOneA64Auth auth bytes st = stepOneA64 bytes st := by
  unfold stepOneA64Auth stepOneA64
  by_cases hh : st.halted = true
  · simp [hh]
  · simp only [hh, Bool.false_eq_true, ↓reduceIte]
    cases hdec : fetchDecodeA64 bytes st.pc.toNat with
    | none => rfl
    | some instr =>
      exact stepInstrA64Auth_eq_of_noMem auth st instr (hnm st.pc.toNat instr hdec)

private theorem execA64Auth_eq_of_bytesNoMem (auth : MemAuth) (bytes : List UInt8)
    (hnm : bytesNoMem bytes) :
    ∀ (fuel : Nat) (st : A64State),
      execA64Auth auth bytes fuel st = execA64 bytes fuel st
  | 0, _ => rfl
  | fuel + 1, st => by
      unfold execA64Auth execA64
      by_cases hh : st.halted = true
      · simp [hh]
      · simp only [hh, Bool.false_eq_true, ↓reduceIte,
          stepOneA64Auth_eq_of_bytesNoMem auth bytes hnm st]
        cases stepOneA64 bytes st with
        | none => rfl
        | some st' => exact execA64Auth_eq_of_bytesNoMem auth bytes hnm fuel st'

/-- Master zero-memory `execA64AbiAuth` lifting lemma: any ARM64 machine-byte program satisfying
    `bytesNoMem` agrees identically between `execA64AbiAuth auth` and `execA64Abi` for
    EVERY `auth : MemAuth` (including `a64MemAuthDenyAll`, 0 readable / 0 writable bytes). -/
theorem execA64AbiAuth_eq_of_bytesNoMem (auth : MemAuth) (bytes : List UInt8)
    (hnm : bytesNoMem bytes) (fuel : Nat) (init : A64AbiInit) :
    execA64AbiAuth auth bytes fuel init = execA64Abi bytes fuel init :=
  execA64Auth_eq_of_bytesNoMem auth bytes hnm fuel (initA64State init)

/-- Executable corollary of `execA64AbiAuth_eq_of_bytesNoMem` via `checkBytesNoMemB`. -/
theorem execA64AbiAuth_eq_of_checkBytesNoMemB (auth : MemAuth) (bytes : List UInt8)
    (hcheck : checkBytesNoMemB bytes = true) (fuel : Nat) (init : A64AbiInit) :
    execA64AbiAuth auth bytes fuel init = execA64Abi bytes fuel init :=
  execA64AbiAuth_eq_of_bytesNoMem auth bytes (bytesNoMem_of_checkBytesNoMemB hcheck) fuel init

private theorem cap_attenuate_noMem : checkBytesNoMemB a64_cap_attenuate_bytes = true := rfl
private theorem mesh_delegate_noMem : checkBytesNoMemB a64_mesh_delegate_bytes = true := rfl
private theorem sip_subsumption_noMem : checkBytesNoMemB a64_sip_subsumption_bytes = true := rfl

private theorem wordsToLeBytes_length (ws : List UInt32) :
    (wordsToLeBytes ws).length = ws.length * 4 := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [wordsToLeBytes, List.length_append, List.length_cons, ih]
    have h4 : (word32ToLeBytes w).length = 4 := rfl
    rw [h4]
    omega

/-- Factored `bytesNoMem` proof for the 33-word `a64_chacha20_quarter_round_bytes` reusing
    `qr_dec_0 .. qr_dec_128` directly (strict 8 MiB `nanoda_bin`-safe!). -/
private theorem chacha20_qr_bytesNoMem : bytesNoMem a64_chacha20_quarter_round_bytes := by
  intro off instr hdec
  obtain ⟨_, hidxLt, hmul⟩ := fetchDecodeA64_some_idx hdec
  have hlen : a64_chacha20_quarter_round_bytes.length / 4 = 33 := by
    unfold a64_chacha20_quarter_round_bytes
    rw [wordsToLeBytes_length]
    rfl
  rw [hlen] at hidxLt
  have h1 : off = (off / 4) * 4 := hmul.symm
  rw [h1] at hdec
  match hq : off / 4 with
  | 0  => rw [hq] at hdec; rw [qr_dec_0] at hdec; cases hdec; rfl
  | 1  => rw [hq] at hdec; rw [qr_dec_4] at hdec; cases hdec; rfl
  | 2  => rw [hq] at hdec; rw [qr_dec_8] at hdec; cases hdec; rfl
  | 3  => rw [hq] at hdec; rw [qr_dec_12] at hdec; cases hdec; rfl
  | 4  => rw [hq] at hdec; rw [qr_dec_16] at hdec; cases hdec; rfl
  | 5  => rw [hq] at hdec; rw [qr_dec_20] at hdec; cases hdec; rfl
  | 6  => rw [hq] at hdec; rw [qr_dec_24] at hdec; cases hdec; rfl
  | 7  => rw [hq] at hdec; rw [qr_dec_28] at hdec; cases hdec; rfl
  | 8  => rw [hq] at hdec; rw [qr_dec_32] at hdec; cases hdec; rfl
  | 9  => rw [hq] at hdec; rw [qr_dec_36] at hdec; cases hdec; rfl
  | 10 => rw [hq] at hdec; rw [qr_dec_40] at hdec; cases hdec; rfl
  | 11 => rw [hq] at hdec; rw [qr_dec_44] at hdec; cases hdec; rfl
  | 12 => rw [hq] at hdec; rw [qr_dec_48] at hdec; cases hdec; rfl
  | 13 => rw [hq] at hdec; rw [qr_dec_52] at hdec; cases hdec; rfl
  | 14 => rw [hq] at hdec; rw [qr_dec_56] at hdec; cases hdec; rfl
  | 15 => rw [hq] at hdec; rw [qr_dec_60] at hdec; cases hdec; rfl
  | 16 => rw [hq] at hdec; rw [qr_dec_64] at hdec; cases hdec; rfl
  | 17 => rw [hq] at hdec; rw [qr_dec_68] at hdec; cases hdec; rfl
  | 18 => rw [hq] at hdec; rw [qr_dec_72] at hdec; cases hdec; rfl
  | 19 => rw [hq] at hdec; rw [qr_dec_76] at hdec; cases hdec; rfl
  | 20 => rw [hq] at hdec; rw [qr_dec_80] at hdec; cases hdec; rfl
  | 21 => rw [hq] at hdec; rw [qr_dec_84] at hdec; cases hdec; rfl
  | 22 => rw [hq] at hdec; rw [qr_dec_88] at hdec; cases hdec; rfl
  | 23 => rw [hq] at hdec; rw [qr_dec_92] at hdec; cases hdec; rfl
  | 24 => rw [hq] at hdec; rw [qr_dec_96] at hdec; cases hdec; rfl
  | 25 => rw [hq] at hdec; rw [qr_dec_100] at hdec; cases hdec; rfl
  | 26 => rw [hq] at hdec; rw [qr_dec_104] at hdec; cases hdec; rfl
  | 27 => rw [hq] at hdec; rw [qr_dec_108] at hdec; cases hdec; rfl
  | 28 => rw [hq] at hdec; rw [qr_dec_112] at hdec; cases hdec; rfl
  | 29 => rw [hq] at hdec; rw [qr_dec_116] at hdec; cases hdec; rfl
  | 30 => rw [hq] at hdec; rw [qr_dec_120] at hdec; cases hdec; rfl
  | 31 => rw [hq] at hdec; rw [qr_dec_124] at hdec; cases hdec; rfl
  | 32 => rw [hq] at hdec; rw [qr_dec_128] at hdec; cases hdec; rfl
  | _ + 33 => omega

/-- Kernel 1 (`a64_cap_attenuate`) permission-checked `execA64AbiAuth` refinement:
    requires **0 readable bytes** (`MemReadableRange auth base 0`) and **0 writable bytes**
    (`MemWritableRange auth base 0`), succeeding identically under ANY `auth : MemAuth`
    (even `a64MemAuthDenyAll` where every page is `PROT_NONE`). -/
theorem a64_cap_attenuate_sound_auth (auth : MemAuth) (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 3 ≤ fuel) :
    MemReadableRange auth (init.regs regX0) 0 ∧
    MemWritableRange auth (init.regs regX0) 0 ∧
    ∃ post,
      execA64AbiAuth auth (wordsToLeBytes a64_lowered_cap_attenuate_words) fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = capAttenuateSpec (init.regs regX0) (init.regs regX1) ∧
      (post.regs regX0 &&& ~~~(init.regs regX0)) = 0#64 ∧
      (post.regs regX0 &&& ~~~0x1f#64) = 0#64 ∧
      post.steps = 3 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post := by
  refine ⟨memReadableRange_zero auth _, memWritableRange_zero auth _, ?_⟩
  rw [a64_lowered_cap_attenuate_matches_pure_sem]
  change ∃ post, execA64AbiAuth auth a64_cap_attenuate_bytes fuel init = some post ∧ _
  rw [execA64AbiAuth_eq_of_checkBytesNoMemB auth a64_cap_attenuate_bytes cap_attenuate_noMem]
  exact a64_cap_attenuate_sound init fuel hpre hfuel

/-- Kernel 2 (`a64_mesh_delegate`) permission-checked `execA64AbiAuth` refinement:
    requires **0 readable bytes** and **0 writable bytes**, succeeding identically under ANY
    `auth : MemAuth` (even `a64MemAuthDenyAll`). -/
theorem a64_mesh_delegate_sound_auth (auth : MemAuth) (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 6 ≤ fuel) :
    MemReadableRange auth (init.regs regX0) 0 ∧
    MemWritableRange auth (init.regs regX0) 0 ∧
    ∃ post,
      execA64AbiAuth auth (wordsToLeBytes a64_lowered_mesh_delegate_words) fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = meshDelegateSpec (init.regs regX0) (init.regs regX1) (init.regs regX2) ∧
      (((init.regs regX0 &&& meshCapDelegateBit) ≠ 0#64 ∧ (init.regs regX2).toNat < 8) →
        (post.regs regX0 &&& ~~~(init.regs regX0)) = 0#64 ∧
        (post.regs regX0 &&& ~~~(init.regs regX1)) = 0#64 ∧
        (init.regs regX2).toNat + 1 ≤ 8) ∧
      post.steps ≤ 6 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post := by
  refine ⟨memReadableRange_zero auth _, memWritableRange_zero auth _, ?_⟩
  rw [a64_lowered_mesh_delegate_matches_pure_sem]
  change ∃ post, execA64AbiAuth auth a64_mesh_delegate_bytes fuel init = some post ∧ _
  rw [execA64AbiAuth_eq_of_checkBytesNoMemB auth a64_mesh_delegate_bytes mesh_delegate_noMem]
  exact a64_mesh_delegate_sound init fuel hpre hfuel

/-- Kernel 3 (`a64_sip_subsumption`) permission-checked `execA64AbiAuth` refinement:
    requires **0 readable bytes** and **0 writable bytes**, succeeding identically under ANY
    `auth : MemAuth` (even `a64MemAuthDenyAll`). -/
theorem a64_sip_subsumption_sound_auth (auth : MemAuth) (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 9 ≤ fuel) :
    MemReadableRange auth (init.regs regX0) 0 ∧
    MemWritableRange auth (init.regs regX0) 0 ∧
    ∃ post,
      execA64AbiAuth auth (wordsToLeBytes a64_lowered_sip_subsumption_words) fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = sipSubsumptionSpec
        (init.regs regX0) (init.regs regX1) (init.regs regX2)
        (init.regs regX3) (init.regs regX4) (init.regs regX5) ∧
      (post.regs regX0 = 0#64 ↔
        sipSubsumes (init.regs regX0) (init.regs regX1) (init.regs regX2)
          (init.regs regX3) (init.regs regX4) (init.regs regX5)) ∧
      post.steps ≤ 9 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post := by
  refine ⟨memReadableRange_zero auth _, memWritableRange_zero auth _, ?_⟩
  rw [a64_lowered_sip_subsumption_matches_pure_sem]
  change ∃ post, execA64AbiAuth auth a64_sip_subsumption_bytes fuel init = some post ∧ _
  rw [execA64AbiAuth_eq_of_checkBytesNoMemB auth a64_sip_subsumption_bytes sip_subsumption_noMem]
  exact a64_sip_subsumption_sound init fuel hpre hfuel

/-- Kernel 5 (`a64_chacha20_quarter_round`) permission-checked `execA64AbiAuth` refinement:
    requires **0 readable bytes** and **0 writable bytes**, succeeding identically under ANY
    `auth : MemAuth` (even `a64MemAuthDenyAll` where every page is `PROT_NONE`). -/
theorem a64_chacha20_quarter_round_sound_auth (auth : MemAuth) (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 33 ≤ fuel) :
    let a0 := BitVec.truncate 32 (init.regs regX0)
    let b0 := BitVec.truncate 32 (init.regs regX1)
    let c0 := BitVec.truncate 32 (init.regs regX2)
    let d0 := BitVec.truncate 32 (init.regs regX3)
    let (a', b', c', d') := chacha20QuarterRoundSpec a0 b0 c0 d0
    MemReadableRange auth (init.regs regX0) 0 ∧
    MemWritableRange auth (init.regs regX0) 0 ∧
    ∃ post,
      execA64AbiAuth auth a64_chacha20_quarter_round_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = BitVec.zeroExtend 64 a' ∧
      post.regs regX1 = BitVec.zeroExtend 64 b' ∧
      post.regs regX2 = BitVec.zeroExtend 64 c' ∧
      post.regs regX3 = BitVec.zeroExtend 64 d' ∧
      post.steps = 33 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post := by
  refine ⟨memReadableRange_zero auth _, memWritableRange_zero auth _, ?_⟩
  have hEq := execA64AbiAuth_eq_of_bytesNoMem auth a64_chacha20_quarter_round_bytes
    chacha20_qr_bytesNoMem fuel init
  have hBase := a64_chacha20_quarter_round_sound init fuel hpre hfuel
  rw [hEq]
  exact hBase

/-- Unified 5-kernel guard-page-safe `MemAuth` coverage theorem (`[P1-27a]`, `[R2-P2-9]`):
    proves ALL 5 AArch64 lowered kernels execute cleanly under strict `PROT_NONE`-adjacent
    `MemAuth` bounds (0R/0W under `a64MemAuthDenyAll` for `a64_cap_attenuate`,
    `a64_mesh_delegate`, `a64_sip_subsumption`, and `a64_chacha20_quarter_round`;
    and strictly 1R/0W at `x1` for `a64_fnv1a_step_u64`), with exact `checkBytesNoMemB`
    distinguishing memory-free vs 1-byte-load kernels, preserving EVERY postcondition from
    each per-function refinement theorem (halting, full register outputs `x0`..`x3`,
    attenuation/delegation/subsumption invariants, exact step bounds, `post.mem = init.mem`,
    and `a64CalleeSavedPreserved init post`). -/
theorem a64_all_5_kernels_guard_page_safe_auth (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 33 ≤ fuel) :
    let auth1 : MemAuth := { canRead := fun a => a == init.regs regX1, canWrite := fun _ => false }
    let a0 := BitVec.truncate 32 (init.regs regX0)
    let b0 := BitVec.truncate 32 (init.regs regX1)
    let c0 := BitVec.truncate 32 (init.regs regX2)
    let d0 := BitVec.truncate 32 (init.regs regX3)
    let (a', b', c', d') := chacha20QuarterRoundSpec a0 b0 c0 d0
    MemReadableRange auth1 (init.regs regX1) 1 ∧
    MemWritableRange auth1 (init.regs regX1) 0 ∧
    checkBytesNoMemB a64_fnv1a_step_u64_bytes = false ∧
    (∃ post,
      execA64AbiAuth a64MemAuthDenyAll (wordsToLeBytes a64_lowered_cap_attenuate_words) fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = capAttenuateSpec (init.regs regX0) (init.regs regX1) ∧
      (post.regs regX0 &&& ~~~(init.regs regX0)) = 0#64 ∧
      (post.regs regX0 &&& ~~~0x1f#64) = 0#64 ∧
      post.steps = 3 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post) ∧
    (∃ post,
      execA64AbiAuth a64MemAuthDenyAll (wordsToLeBytes a64_lowered_mesh_delegate_words) fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = meshDelegateSpec (init.regs regX0) (init.regs regX1) (init.regs regX2) ∧
      (((init.regs regX0 &&& meshCapDelegateBit) ≠ 0#64 ∧ (init.regs regX2).toNat < 8) →
        (post.regs regX0 &&& ~~~(init.regs regX0)) = 0#64 ∧
        (post.regs regX0 &&& ~~~(init.regs regX1)) = 0#64 ∧
        (init.regs regX2).toNat + 1 ≤ 8) ∧
      post.steps ≤ 6 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post) ∧
    (∃ post,
      execA64AbiAuth a64MemAuthDenyAll (wordsToLeBytes a64_lowered_sip_subsumption_words) fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = sipSubsumptionSpec (init.regs regX0) (init.regs regX1)
        (init.regs regX2) (init.regs regX3) (init.regs regX4) (init.regs regX5) ∧
      (post.regs regX0 = 0#64 ↔
        sipSubsumes (init.regs regX0) (init.regs regX1) (init.regs regX2)
          (init.regs regX3) (init.regs regX4) (init.regs regX5)) ∧
      post.steps ≤ 9 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post) ∧
    (∃ post,
      execA64AbiAuth auth1 a64_fnv1a_step_u64_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = fnv1aStep64Spec (init.regs regX0) (init.mem (init.regs regX1)) ∧
      post.steps = 14 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post) ∧
    (∃ post,
      execA64AbiAuth a64MemAuthDenyAll a64_chacha20_quarter_round_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = BitVec.zeroExtend 64 a' ∧
      post.regs regX1 = BitVec.zeroExtend 64 b' ∧
      post.regs regX2 = BitVec.zeroExtend 64 c' ∧
      post.regs regX3 = BitVec.zeroExtend 64 d' ∧
      post.steps = 33 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post) := by
  intro auth1 a0 b0 c0 d0
  have hread1 : MemReadableRange auth1 (init.regs regX1) 1 := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [auth1, BitVec.add_zero]
  have ⟨_, _, h1⟩ := a64_cap_attenuate_sound_auth a64MemAuthDenyAll init fuel hpre (by omega)
  have ⟨_, _, h2⟩ := a64_mesh_delegate_sound_auth a64MemAuthDenyAll init fuel hpre (by omega)
  have ⟨_, _, h3⟩ := a64_sip_subsumption_sound_auth a64MemAuthDenyAll init fuel hpre (by omega)
  have h4 := a64_fnv1a_step_u64_sound_auth auth1 init fuel hpre hread1 (by omega)
  have ⟨_, _, h5⟩ := a64_chacha20_quarter_round_sound_auth a64MemAuthDenyAll init fuel hpre hfuel
  exact ⟨hread1, memWritableRange_zero auth1 _, rfl, h1, h2, h3, h4, h5⟩

end Aarch64LowerRefinement

#print axioms Aarch64LowerRefinement.a64_lowered_cap_attenuate_matches_pure_sem
#print axioms Aarch64LowerRefinement.a64_lowered_mesh_delegate_matches_pure_sem
#print axioms Aarch64LowerRefinement.a64_lowered_sip_subsumption_matches_pure_sem
#print axioms Aarch64LowerRefinement.a64_fnv1a_kat_foobar
#print axioms Aarch64LowerRefinement.a64_fnv1a_step_u64_validates
#print axioms Aarch64LowerRefinement.a64_fnv1a_step_u64_sound_auth
#print axioms Aarch64LowerRefinement.a64_fnv1a_step_u64_sound
#print axioms Aarch64LowerRefinement.a64_chacha20_quarter_round_kat_rfc8439
#print axioms Aarch64LowerRefinement.a64_chacha20_quarter_round_validates
#print axioms Aarch64LowerRefinement.a64_chacha20_quarter_round_sound
#print axioms Aarch64LowerRefinement.a64_fnv1a_tamper_1bit_rejected
#print axioms Aarch64LowerRefinement.a64_chacha20_tamper_1bit_rejected
#print axioms Aarch64LowerRefinement.a64_callee_saved_x19_clobber_rejected
#print axioms Aarch64LowerRefinement.a64_fnv1a_legacy_ldr64_faults_on_1byte_guard
#print axioms Aarch64LowerRefinement.execA64AbiAuth_eq_of_checkBytesNoMemB
#print axioms Aarch64LowerRefinement.a64_cap_attenuate_sound_auth
#print axioms Aarch64LowerRefinement.a64_mesh_delegate_sound_auth
#print axioms Aarch64LowerRefinement.a64_sip_subsumption_sound_auth
#print axioms Aarch64LowerRefinement.a64_chacha20_quarter_round_sound_auth
#print axioms Aarch64LowerRefinement.a64_all_5_kernels_guard_page_safe_auth
