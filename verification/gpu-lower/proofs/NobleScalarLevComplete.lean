import NobleNativeSrc
import NobleByteLevenshtein
import NobleByteLevRegions

/-!
# Native Refinement & Minimum Edit-Cost Equivalence for `kernels/search/levenshtein_scalar.nssa`

Proves end-to-end native refinement, exact minimum edit-cost equivalence against
`NobleByteLev.scalar` / `NobleByteLev.D` / `NobleByteLev.Optimal`, and closed-form
`ResourceUnit::InclusiveNativeInstructions` termination bounds for the exact `415 B`
(`116`-instruction, `22`-fragment) regalloc-lowered x86-64 binary of
`kernels/search/levenshtein_scalar.nssa` (`noble_levenshtein_scalar`):

1. **Exact Image & Decoding (`decoded_image`, `image_bound_ok`):**
   - Contains the exact `415 B` regalloc-lowered x86-64 bytes of `noble_levenshtein_scalar`
     (`regalloc_text_blake3 = e85f5dafb7d85e13c92e861ee522a5b482825deb11620b722b7c4ed7b7786734`)
     and verifies `checkLayout image = some (415, 116)` and
     `ImageBound layout (imageBytes layout.image) = true`.
2. **Direct Native x86-64 Refinement over `NobleRegionMachine` (`valid_run`):**
   - For every valid `byte-levenshtein/v1` call (`valid frameContract a = true`, arbitrary
     `stackMem0 : Mem`, `0 ≤ m ≤ n ≤ 1073741823`, arbitrary input bytes):
     * executes deterministically within closed-form fragment bound `scalarFragBound a.m a.n`
       and exact inclusive native-instruction bound `scalarInsnBound a.m a.n` (NO existential `∃ N`!),
     * restores `rsp` and all System V callee-saved registers (`rbx, rbp, r12..r15`) and returns
       to `readMem64Le a.stackMem0 a.sp`,
     * returns `(t.r .rax).toNat = NobleByteLev.scalar a.x a.y = NobleByteLev.D a.x a.y`,
       establishing `NobleByteLev.Optimal a.x a.y (t.r .rax).toNat`,
     * preserves all caller-visible read-only regions (16-byte header + input buffer) byte-for-byte.
3. **Fail-Closed Admission Refusal (`reject_run`):**
   - Out-of-range calls (`n > 1073741823 ∨ m > n`) return `-1` (`0xffffffffffffffff#64`) in
     `≤ 3` fragments (`≤ 48` native instructions) with zero heap writes and full frame restoration.
4. **Source-Program Equivalence (`source_eq_scalar`, `source_eq_native`):**
   - Proves the parsed `SWBreakProg` (`source`) of `kernels/search/levenshtein_scalar.nssa`
     agrees with `NobleByteLev.scalar` / `NobleByteLev.D` and the native x86-64 binary, and
     bounds `sourceMeasure source` by the closed-form `scalarSourceBound a.m a.n`.
5. **Constructive Non-Vacuity Witnesses:**
   - Concrete valid calls exercising `m = 0` (`"abcde"` → `5`), `"cat"`→`"cut"` (`1`),
     `"kitten"`→`"sitting"` (`3`), and fail-closed refusal (`m = 5 > n = 3` → `-1`).

Axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]` (`0 sorryAx`, `0` native axioms).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace NobleByteLev.Scalar

open X86_64ScalarSuperoptSem X86_64RegAllocSem
open NobleByteLev NobleByteLev.Native
open NobleNative (Path tick evalCode execRegionInsns runMachine ImageBound imageBytes
  maxFragInsns fragInsnCount path_execRegionInsns execRegionInsns_runMachine execRegionInsns_done
  execRegionInsns_more callerVisibleMem)
open NobleNative.Sym (E F Obl Ctx St Env Rel symRun applyWrites run_sound lookup)
open NobleNative.Refine (SEnv SMem memOf toNat_add_w add_w_add)
open NobleBoundedBreakSem (SWBreakStmt SWBreakProg evalSWBreakProg)

/-! ## 1. Exact `415 B` Regalloc-Lowered x86-64 Image & `SWBreakProg` Source -/

def b000 : Fragment := ⟨0x0, [
    0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec,
    0x40, 0x49, 0x89, 0xf8, 0x49, 0x89, 0xf1, 0x48, 0x89, 0x55, 0xf0, 0x48, 0x89, 0x4d, 0xd0, 0x48,
    0x81, 0x7d, 0xd0, 0xff, 0xff, 0xff, 0x3f, 0x0f, 0x96, 0xc0, 0x44, 0x0f, 0xb6, 0xd0, 0x48, 0x8b,
    0x45, 0xf0]⟩

def b032 : Fragment := ⟨0x32, [
    0x48, 0x8b, 0x4d, 0xd0, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x44, 0x0f, 0xb6, 0xd8, 0x4c, 0x89,
    0xd3, 0x4c, 0x21, 0xdb, 0x48, 0xc7, 0xc0, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x45, 0xc0, 0x48,
    0x85, 0xdb, 0x0f, 0x84, 0x32, 0x01, 0x00, 0x00]⟩

def b05a : Fragment := ⟨0x5a, [
    0x48, 0x83, 0x7d, 0xf0, 0x00, 0x0f, 0x85, 0x0d, 0x00, 0x00, 0x00]⟩

def b065 : Fragment := ⟨0x65, [
    0x48, 0x8b, 0x45, 0xd0, 0x48, 0x89, 0x45, 0xc0, 0xe9, 0x1a, 0x01, 0x00, 0x00]⟩

def b072 : Fragment := ⟨0x72, [
    0x4d, 0x8b, 0x10, 0x4d, 0x8b, 0x58, 0x08, 0x4c, 0x89, 0xc8, 0x4c, 0x01, 0xd0, 0x48, 0x89, 0x45,
    0xe0, 0x4c, 0x89, 0xc8, 0x4c, 0x01, 0xd8, 0x48, 0x89, 0x45, 0xc8, 0x4d, 0x89, 0xc6, 0x49, 0x83,
    0xc6, 0x10, 0x45, 0x31, 0xc0]⟩

def b097 : Fragment := ⟨0x97, [
    0x48, 0x8b, 0x4d, 0xf0, 0x49, 0x39, 0xc8, 0x0f, 0x83, 0x1a, 0x00, 0x00, 0x00]⟩

def b0a4 : Fragment := ⟨0xa4, [
    0x4d, 0x89, 0xc1, 0x49, 0xc1, 0xe1, 0x02, 0x4d, 0x89, 0xc2, 0x49, 0x83, 0xc2, 0x01, 0x47, 0x89,
    0x14, 0x0e]⟩

def b0b6 : Fragment := ⟨0xb6, [
    0x49, 0xff, 0xc0, 0xe9, 0xd9, 0xff, 0xff, 0xff]⟩

def b0be : Fragment := ⟨0xbe, [
    0x45, 0x31, 0xff, 0x45, 0x31, 0xed, 0x31, 0xc0, 0x48, 0x89, 0x45, 0xd8]⟩

def b0ca : Fragment := ⟨0xca, [
    0x48, 0x8b, 0x45, 0xd8, 0x48, 0x8b, 0x4d, 0xd0, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xad, 0x00, 0x00,
    0x00]⟩

def b0db : Fragment := ⟨0xdb, [
    0x4c, 0x8b, 0x45, 0xd8, 0x49, 0x83, 0xc0, 0x01, 0x48, 0x8b, 0x7d, 0xc8, 0x48, 0x8b, 0x4d, 0xd8,
    0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x89, 0x45, 0xe8, 0x4c, 0x8b, 0x7d, 0xd8, 0x4d, 0x89, 0xc5, 0x45,
    0x31, 0xc9]⟩

def b0fd : Fragment := ⟨0xfd, [
    0x48, 0x8b, 0x4d, 0xf0, 0x49, 0x39, 0xc9, 0x0f, 0x83, 0x6e, 0x00, 0x00, 0x00]⟩

def b10a : Fragment := ⟨0x10a, [
    0x4d, 0x89, 0xca, 0x49, 0xc1, 0xe2, 0x02, 0x47, 0x8b, 0x1c, 0x16, 0x48, 0x8b, 0x7d, 0xe0, 0x46,
    0x0f, 0xb6, 0x04, 0x0f, 0x48, 0x8b, 0x4d, 0xe8, 0x49, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x0f, 0xb6,
    0xd8, 0x49, 0x89, 0xd8, 0x49, 0x83, 0xf0, 0x01, 0x4c, 0x89, 0xd8, 0x48, 0x83, 0xc0, 0x01, 0x48,
    0x89, 0x45, 0xf8, 0x4c, 0x89, 0xeb, 0x48, 0x83, 0xc3, 0x01]⟩

def b144 : Fragment := ⟨0x144, [
    0x4d, 0x89, 0xfc, 0x4d, 0x01, 0xc4, 0x4c, 0x8b, 0x45, 0xf8, 0x4c, 0x39, 0xc3, 0x0f, 0x83, 0x03,
    0x00, 0x00, 0x00]⟩

def b157 : Fragment := ⟨0x157, [
    0x49, 0x89, 0xd8]⟩

def b15a : Fragment := ⟨0x15a, [
    0x4d, 0x39, 0xc4, 0x0f, 0x83, 0x03, 0x00, 0x00, 0x00]⟩

def b163 : Fragment := ⟨0x163, [
    0x4d, 0x89, 0xe0]⟩

def b166 : Fragment := ⟨0x166, [
    0x4d, 0x89, 0xdf, 0x4d, 0x89, 0xc5, 0x47, 0x89, 0x04, 0x16]⟩

def b170 : Fragment := ⟨0x170, [
    0x49, 0xff, 0xc1, 0xe9, 0x85, 0xff, 0xff, 0xff]⟩

def b178 : Fragment := ⟨0x178, [
    0x48, 0x8b, 0x45, 0xd8, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x45, 0xd8, 0xe9, 0x42, 0xff, 0xff, 0xff]⟩

def b188 : Fragment := ⟨0x188, [
    0x4c, 0x89, 0x6d, 0xc0]⟩

def b18c : Fragment := ⟨0x18c, [
    0x48, 0x8b, 0x45, 0xc0, 0x48, 0x83, 0xc4, 0x40, 0x5d, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41,
    0x5c, 0x5b, 0xc3]⟩

def image : List Fragment := [
  b000, b032, b05a, b065, b072, b097, b0a4, b0b6, b0be, b0ca, b0db, b0fd,
  b10a, b144, b157, b15a, b163, b166, b170, b178, b188, b18c]

set_option maxHeartbeats 5000000 in
theorem decoded_image : checkLayout image = some (415, 116) := by rfl

def layout : NobleNative.Layout := ⟨image, [.rbx, .r12, .r13, .r14, .r15], 64⟩

/-- The `byte-levenshtein/v1` contract at this build's 112-byte frame (`64 B` locals + `48 B` pushes). -/
def frameContract : NobleByteLev.Native.Layout := ⟨[], 64, fun m => 2048 + 40 * m⟩

theorem frame_extent : layout.locals = 64 ∧ layout.frame = 112 ∧ layout.top = 48 :=
  ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 5000000 in
theorem image_bound_ok : ImageBound layout (imageBytes layout.image) = true := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem image_bytes_len : (imageBytes layout.image).length = 415 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
theorem max_frag_insns : maxFragInsns layout = 16 := by
  decide +kernel

/-- Closed-form fragment bound in `(m, n)` (zero existential fuel). -/
def scalarFragBound (m n : Nat) : Nat := 3 * m + n * (8 * m + 4) + 12

/-- Closed-form `ResourceUnit::InclusiveNativeInstructions` bound derived from `scalarFragBound`. -/
def scalarInsnBound (m n : Nat) : Nat := scalarFragBound m n * maxFragInsns layout

/-- Closed-form source-level sync-segment bound for `source`. -/
def scalarSourceBound (m n : Nat) : Nat := m + n * (m + 2) + 4

/-- Returns to the caller with the stack pointer and all System V callee-saved registers restored. -/
def restored (a : Call) (t : NobleNative.Cpu) : Bool :=
  t.ok && t.returned == some (readMem64Le a.stackMem0 a.sp) &&
  t.r .rsp == a.sp + 8 && t.r .rbx == a.regs .rbx && t.r .rbp == a.regs .rbp &&
  t.r .r12 == a.regs .r12 && t.r .r13 == a.regs .r13 && t.r .r14 == a.regs .r14 &&
  t.r .r15 == a.regs .r15

/-- Body of source loop 0 (row seeding `dp[0..m-1]`). -/
def loop0 : SWBreakStmt :=
  (.pair
    (.binOp .shl 21 20 6)
    (.pair
      (.binOp .add 22 20 5)
      (.store .ram .u32 19 21 22)))

/-- Body of source loop 2 (inner Wagner–Fischer column sweep `j0 = 0..m-1`). -/
def loop2 : SWBreakStmt :=
  (.pair
    (.pair
      (.pair
        (.pair
          (.binOp .shl 29 28 6)
          (.load .ram .u32 30 19 29))
        (.pair
          (.load .ram .u8 31 17 28)
          (.binOp .eq 32 31 27)))
      (.pair
        (.pair
          (.binOp .bxor 33 32 5)
          (.binOp .add 34 30 5))
        (.pair
          (.binOp .add 35 24 5)
          (.binOp .add 36 23 33))))
    (.pair
      (.pair
        (.pair
          (.copy 37 34)
          (.binOp .ult 38 35 37))
        (.pair
          (.ifNz 38
            (.copy 37 35)
            .nop)
          (.binOp .ult 39 36 37)))
      (.pair
        (.pair
          (.ifNz 39
            (.copy 37 36)
            .nop)
          (.copy 23 30))
        (.pair
          (.copy 24 37)
          (.store .ram .u32 19 29 37)))))

/-- Body of source loop 1 (outer row sweep `i0 = 0..n-1`). -/
def loop1 : SWBreakStmt :=
  (.pair
    (.pair
      (.binOp .add 26 25 5)
      (.load .ram .u8 27 18 25))
    (.pair
      (.copy 23 25)
      (.pair
        (.copy 24 26)
        (.forLoop 2 28 loop2))))

def branch1 : SWBreakStmt :=
  (.pair
    (.pair
      (.pair
        (.load .ram .u64 15 0 4)
        (.load .ram .u64 16 0 7))
      (.pair
        (.binOp .add 17 1 15)
        (.pair
          (.binOp .add 18 1 16)
          (.binOp .add 19 0 8))))
    (.pair
      (.pair
        (.forLoop 2 20 loop0)
        (.setConst 23 0x0#64))
      (.pair
        (.setConst 24 0x0#64)
        (.pair
          (.forLoop 3 25 loop1)
          (.copy 13 24)))))

def branch0 : SWBreakStmt :=
  (.pair
    (.binOp .eq 14 2 4)
    (.ifNz 14
      (.copy 13 3)
      branch1))

/-- Parsed `SWBreakProg` source body of `kernels/search/levenshtein_scalar.nssa`. -/
def source : SWBreakProg := ⟨40, 0, 13,
    (.pair
      (.pair
        (.pair
          (.setConst 4 0x0#64)
          (.setConst 5 0x1#64))
        (.pair
          (.setConst 6 0x2#64)
          (.pair
            (.setConst 7 0x8#64)
            (.setConst 8 0x10#64))))
      (.pair
        (.pair
          (.setConst 9 0x3fffffff#64)
          (.pair
            (.binOp .ule 10 3 9)
            (.binOp .ule 11 2 3)))
        (.pair
          (.binOp .band 12 10 11)
          (.pair
            (.setConst 13 0xffffffffffffffff#64)
            (.ifNz 12
              branch0
              .nop)))))⟩

/-! ## 2. 4-Byte Scratch Load/Store Roundtrip & Row Representation Lemmas -/

private theorem byte_term_lsb (v : W) (k j : Nat) (_hk : k < 4) (hj : j < 64) :
    (((v >>> (8 * k)).toNat.toUInt8.toBitVec.setWidth 64) <<< (8 * k)).getLsbD j =
      if 8 * k ≤ j ∧ j < 8 * k + 8 then v.getLsbD j else false := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hge : 8 * k ≤ j
  · have hnotlt : ¬ j < 8 * k := by omega
    simp only [hnotlt, decide_false, Bool.not_false, Bool.true_and, hj, decide_true]
    rw [BitVec.getLsbD_setWidth]
    by_cases hlt : j - 8 * k < 8
    · have hlt64 : j - 8 * k < 64 := by omega
      have hband : 8 * k ≤ j ∧ j < 8 * k + 8 := by omega
      simp only [hlt64, decide_true, Bool.true_and, hband]
      have htb : (v >>> (8 * k)).toNat.toUInt8.toBitVec = BitVec.ofNat 8 (v >>> (8 * k)).toNat := rfl
      rw [htb, BitVec.getLsbD_ofNat]
      simp only [hlt, decide_true, Bool.true_and]
      have htest : (v >>> (8 * k)).toNat.testBit (j - 8 * k) =
          (v >>> (8 * k)).getLsbD (j - 8 * k) := rfl
      rw [htest, BitVec.getLsbD_ushiftRight]
      congr 1; omega
    · have hnotband : ¬ (8 * k ≤ j ∧ j < 8 * k + 8) := by omega
      simp only [hnotband, ↓reduceIte]
      have hge8 : 8 ≤ j - 8 * k := by omega
      have hzero := BitVec.getLsbD_of_ge ((v >>> (8 * k)).toNat.toUInt8.toBitVec) (j - 8 * k) hge8
      rw [hzero, Bool.and_false]
  · have hlt : j < 8 * k := by omega
    have hnotband : ¬ (8 * k ≤ j ∧ j < 8 * k + 8) := by omega
    simp [hlt, hnotband]

private theorem loadBytes1_eq (h : Buf) (o : Nat) (b : UInt8) (hg : h[o]? = some (some b)) :
    loadBytes h o 1 = some (w b.toNat) := by
  have hbt : b.toBitVec.setWidth 64 = w b.toNat := by
    apply BitVec.eq_of_toNat_eq
    have hb : b.toNat < 256 := b.toBitVec.isLt
    simp [w, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega)]
  simp only [loadBytes, Nat.add_zero, hg, Option.join_some, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, hbt]
  simp

private theorem loadBytes4_writeBytes4 (i : Nat) (v : W) (buf : Buf) (hb : i + 4 ≤ buf.size)
    (hv : v.toNat < 2 ^ 32) :
    loadBytes (writeBytes i v 4 buf) i 4 = some v := by
  have hg : ∀ k, k < 4 → (writeBytes i v 4 buf)[i + k]? = some (some (v >>> (8 * k)).toNat.toUInt8) :=
    fun k hk => writeBytes_get_written i v 4 buf k hk hb
  have h0 := hg 0 (by decide); have h1 := hg 1 (by decide)
  have h2 := hg 2 (by decide); have h3 := hg 3 (by decide)
  simp only [loadBytes, h0, h1, h2, h3, Option.join_some, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, Option.some.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_or,
    byte_term_lsb v 0 j (by decide) hj,
    byte_term_lsb v 1 j (by decide) hj,
    byte_term_lsb v 2 j (by decide) hj,
    byte_term_lsb v 3 j (by decide) hj]
  by_cases h0j : j < 8
  · simp [h0j, show ¬ (8 ≤ j) by omega, show ¬ (16 ≤ j) by omega, show ¬ (24 ≤ j) by omega]
  · by_cases h1j : j < 16
    · simp [h0j, h1j, show 8 ≤ j by omega, show ¬ (16 ≤ j) by omega, show ¬ (24 ≤ j) by omega]
    · by_cases h2j : j < 24
      · simp [h0j, h1j, h2j, show 16 ≤ j by omega, show ¬ (24 ≤ j) by omega]
      · by_cases h3j : j < 32
        · simp [h0j, h1j, h2j, h3j, show 24 ≤ j by omega]
        · have hge32 : ¬ (j < 32) := h3j
          simp only [show ¬ (j < 8) by omega, show ¬ (j < 16) by omega, show ¬ (j < 24) by omega,
            hge32, and_false, ↓reduceIte]
          have hdiv : v.toNat / 2 ^ j = 0 := by
            apply Nat.div_eq_of_lt
            have hpow : 2 ^ 32 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]

private theorem loadBytes4_congr (i : Nat) (b1 b2 : Buf)
    (h : ∀ k, k < 4 → b1[i + k]? = b2[i + k]?) :
    loadBytes b1 i 4 = loadBytes b2 i 4 := by
  have h0 := h 0 (by decide); have h1 := h 1 (by decide)
  have h2 := h 2 (by decide); have h3 := h 3 (by decide)
  simp only [loadBytes, h0, h1, h2, h3]

private theorem loadBytes4_writeBytes4_other (i j : Nat) (v : W) (buf : Buf)
    (hdisj : j + 4 ≤ i ∨ i + 4 ≤ j) :
    loadBytes (writeBytes i v 4 buf) j 4 = loadBytes buf j 4 := by
  apply loadBytes4_congr
  intro k hk
  rcases hdisj with hlt | hle
  · exact writeBytes_get_of_lt i v 4 buf (j + k) (by omega)
  · exact writeBytes_get_of_le i v 4 buf (j + k) (by omega)

/-- Scratch buffer `heap` preserves the read-only header `[0..16)` and input `[16+space..)`
of `toCall space a`. -/
def RoPreserved (a : Call) (space : Nat) (heap : Buf) : Prop :=
  heap.size = NobleNative.total (regions space a) ∧
  (∀ k, k < 16 → heap[k]? = (heap0 space a)[k]?) ∧
  (∀ k, k < a.input.size → heap[16 + space + k]? = (heap0 space a)[16 + space + k]?)

private theorem RoPreserved.refl (a : Call) (space : Nat) :
    RoPreserved a space (heap0 space a) := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩
  simp [heap0, regions, NobleNative.total, leBytes, Array.size_append, Array.size_replicate,
    Array.size_map]

private theorem RoPreserved.write_scr {a : Call} {space off : Nat} {v : W} {heap : Buf}
    (hro : RoPreserved a space heap) (hoff : off + 4 ≤ space) :
    RoPreserved a space (writeBytes (16 + off) v 4 heap) := by
  refine ⟨by rw [writeBytes_size]; exact hro.1, ?_, ?_⟩
  · intro k hk
    rw [writeBytes_get_of_lt (16 + off) v 4 heap k (by omega)]
    exact hro.2.1 k hk
  · intro k hk
    rw [writeBytes_get_of_le (16 + off) v 4 heap (16 + space + k) (by omega)]
    exact hro.2.2 k hk

private theorem RoPreserved.callerVisible_ro {a : Call} {space : Nat} {heap : Buf}
    (hro : RoPreserved a space heap) :
    ∀ p o, NobleNative.locate (regions space a) 0 p.toNat 1 = some (o, false) →
      callerVisibleMem (toCall space a) heap p =
        callerVisibleMem (toCall space a) (toCall space a).heap0 p := by
  intro p o hloc
  simp only [callerVisibleMem, toCall, hloc]
  simp only [regions, NobleNative.locate] at hloc
  split at hloc
  · cases hloc
    rename_i h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rw [hro.2.1 _ (by omega)]
  · split at hloc
    · cases hloc
    · split at hloc
      · cases hloc
        rename_i h3
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        have hidx : 0 + 16 + space + (p.toNat - a.io.toNat) = 16 + space + (p.toNat - a.io.toNat) := by omega
        rw [hidx, hro.2.2 _ (by omega)]
      · cases hloc

/-- Every byte-levenshtein DP cell `D (a.x.take k) (a.y.take i)` fits strictly below `2^30`
when `a.m ≤ a.n ≤ 1073741823`. -/
private theorem D_take_lt (a : Call) (hv : valid frameContract a = true) (k i : Nat) :
    D (a.x.take k) (a.y.take i) ≤ a.n := by
  obtain ⟨hx, hy, hmn, _⟩ := valid_extent hv
  have hb := D_bound (a.x.take k) (a.y.take i)
  have h1 : (a.x.take k).length ≤ a.m := by rw [List.length_take, hx]; exact Nat.min_le_right _ _
  have h2 : (a.y.take i).length ≤ a.n := by rw [List.length_take, hy]; exact Nat.min_le_right _ _
  omega

/-- Scratch DP row invariant: for every `j < k`, scratch slot `16 + 4 * j` holds the 32-bit word
`D (a.x.take (j + 1)) (a.y.take i)`. -/
def RowInv (a : Call) (heap : Buf) (i k : Nat) : Prop :=
  ∀ j, j < k → loadBytes heap (16 + 4 * j) 4 = some (w (D (a.x.take (j + 1)) (a.y.take i)))

/-- Mixed DP row invariant during an inner sweep at column `j0`:
columns `< j0` hold row `i0 + 1`, and columns `j0 .. m - 1` still hold row `i0`. -/
def InnerRowInv (a : Call) (heap : Buf) (i0 j0 : Nat) : Prop :=
  (∀ j, j < j0 → loadBytes heap (16 + 4 * j) 4 = some (w (D (a.x.take (j + 1)) (a.y.take (i0 + 1))))) ∧
  (∀ j, j0 ≤ j → j < a.m → loadBytes heap (16 + 4 * j) 4 = some (w (D (a.x.take (j + 1)) (a.y.take i0))))

/-! ## 3. Native Machine Structural Invariant & Factored Segment Lemmas -/

def scalarCodes : List Code := NobleNative.program layout

private theorem program_eq_scalarCodes : NobleNative.program layout = scalarCodes := rfl

/-- Stack-frame invariant after `b000`: saved callee-saved registers live at offsets `8..48`,
`rbp = a.sp - 48`, `rsp = a.sp - 112`, `m` at `stack 64`, `n` at `stack 96`. -/
def FrameInv (a : Call) (s : NobleNative.Cpu) : Prop :=
  s.ok = true ∧
  s.returned = none ∧
  s.r .rbp = a.sp - w 48 ∧
  s.r .rsp = a.sp - w 112 ∧
  s.stack 8  = some (a.regs .rbx) ∧
  s.stack 16 = some (a.regs .r12) ∧
  s.stack 24 = some (a.regs .r13) ∧
  s.stack 32 = some (a.regs .r14) ∧
  s.stack 40 = some (a.regs .r15) ∧
  s.stack 48 = some (a.regs .rbp) ∧
  s.stack 64 = some (a.regs .rdx) ∧
  s.stack 96 = some (a.regs .rcx)

private theorem FrameInv.s64 {a : Call} {s : NobleNative.Cpu} (hf : FrameInv a s) :
    s.stack 64 = some (a.regs .rdx) := hf.2.2.2.2.2.2.2.2.2.2.1

private theorem FrameInv.s96 {a : Call} {s : NobleNative.Cpu} (hf : FrameInv a s) :
    s.stack 96 = some (a.regs .rcx) := hf.2.2.2.2.2.2.2.2.2.2.2

/-- Helper: `Sym.Rel` preserves `FrameInv` whenever the symbolic run leaves offsets `8..48, 64, 96`
untouched in `S.stack`. -/
private theorem rel_preserves_frame {a : Call} {space : Nat} {c : Ctx} {S : St} {t : NobleNative.Cpu}
    (hf : FrameInv a c.s) (rel : Rel layout (toCall space a) c S t)
    (h8  : lookup 8 S.stack = none)  (h16 : lookup 16 S.stack = none)
    (h24 : lookup 24 S.stack = none) (h32 : lookup 32 S.stack = none)
    (h40 : lookup 40 S.stack = none) (h48 : lookup 48 S.stack = none)
    (h64 : lookup 64 S.stack = none) (h96 : lookup 96 S.stack = none) :
    FrameInv a t := by
  refine ⟨rel.ok, rel.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rel.regs .rbp]; simp only [NobleNative.Sym.Regs.get, rel.bp, E.eval]; exact hf.2.2.1
  · rw [rel.regs .rsp]; simp only [NobleNative.Sym.Regs.get, rel.sp, E.eval]; exact hf.2.2.2.1
  · rw [rel.keep 8  (by decide) (by decide) h8];  exact hf.2.2.2.2.1
  · rw [rel.keep 16 (by decide) (by decide) h16]; exact hf.2.2.2.2.2.1
  · rw [rel.keep 24 (by decide) (by decide) h24]; exact hf.2.2.2.2.2.2.1
  · rw [rel.keep 32 (by decide) (by decide) h32]; exact hf.2.2.2.2.2.2.2.1
  · rw [rel.keep 40 (by decide) (by decide) h40]; exact hf.2.2.2.2.2.2.2.2.1
  · rw [rel.keep 48 (by decide) (by decide) h48]; exact hf.2.2.2.2.2.2.2.2.2.1
  · rw [rel.keep 64 (by decide) (by decide) h64]; exact hf.2.2.2.2.2.2.2.2.2.2.1
  · rw [rel.keep 96 (by decide) (by decide) h96]; exact hf.2.2.2.2.2.2.2.2.2.2.2

/-- General valid-call helper for both valid calls and admission-rejection calls:
only requires `NobleNative.valid layout rc = true`. -/
private theorem sp_sub_toNat {sp k : Nat} (hsp : sp < 2 ^ 64) (hk : k ≤ sp) :
    (w sp - w k).toNat = sp - k := by
  rw [BitVec.toNat_sub, w_toNat sp hsp, w_toNat k (by omega)]
  have : 2 ^ 64 - k + sp = (sp - k) + 2 ^ 64 := by omega
  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem valid_sp_parts {rc : NobleNative.Call} (hv : NobleNative.valid layout rc = true) :
    112 ≤ rc.sp.toNat ∧ rc.sp.toNat % 16 = 8 ∧ rc.sp.toNat + 8 < 2 ^ 64 := by
  have hfr : layout.frame = 112 := rfl
  simp only [NobleNative.valid, hfr, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  omega

private theorem toNat_sub_small {p : W} {k : Nat} (hk : k ≤ p.toNat) :
    (p - w k).toNat = p.toNat - k := by
  have hp := p.isLt
  have hpw : w p.toNat = p := BitVec.eq_of_toNat_eq (w_toNat _ hp)
  have h := sp_sub_toNat hp hk
  rwa [hpw] at h

private theorem sub_sub_w (p : W) (a b : Nat) : p - w a - w b = p - w (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, w, BitVec.toNat_ofNat]
  omega

private theorem sub_add_w (p : W) (a b : Nat) (h : b ≤ a) : p - w a + w b = p - w (a - b) := by
  have heq : w a = w (a - b) + w b := by
    rw [show w (a - b) + w b = w ((a - b) + b) by simp [w, BitVec.ofNat_add], Nat.sub_add_cancel h]
  rw [heq]
  bv_omega

private def codeB000 : Code := ⟨0, 0x32, [
    .reg (.pushReg .rbx), .reg (.pushReg .r12), .reg (.pushReg .r13),
    .reg (.pushReg .r14), .reg (.pushReg .r15), .reg (.pushReg .rbp),
    .reg (.movRR .rbp .rsp), .reg (.aluRI8 .sub .rsp 0x40#8),
    .reg (.movRR .r8 .rdi), .reg (.movRR .r9 .rsi),
    .store false ⟨.rbp, none, (-16 : BitVec 64)⟩ .rdx,
    .store false ⟨.rbp, none, (-48 : BitVec 64)⟩ .rcx,
    .cmpSlot 48 0x3fffffff#64,
    .reg (.setccAl .ule), .reg (.movzxAl .r10),
    .load false .rax ⟨.rbp, none, (-16 : BitVec 64)⟩]⟩

private def codeB18c : Code := ⟨0x18c, 0x19f, [
    .load false .rax ⟨.rbp, none, (-64 : BitVec 64)⟩,
    .reg (.aluRI8 .add .rsp 0x40#8),
    .reg (.popReg .rbp), .reg (.popReg .r15), .reg (.popReg .r14),
    .reg (.popReg .r13), .reg (.popReg .r12), .reg (.popReg .rbx),
    .reg .ret]⟩

private theorem atPC_b000 : NobleNative.atPC layout 0x0 = some codeB000 := rfl

private theorem atPC_b18c : NobleNative.atPC layout 0x18c = some codeB18c := rfl

private theorem low8_setcc (v : W) (b : Bool) :
    ((v &&& 0xffffffffffffff00) ||| BitVec.ofNat 64 b.toNat) &&& 255 =
      BitVec.ofNat 64 b.toNat := by
  cases b <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  · by_cases h8 : i < 8
    · have h0 : (0xffffffffffffff00#64 : W).getLsbD i = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      simp [h0]
    · have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt255 : 255 < 2 ^ i := by omega
      have h255 : (255#64 : W).getLsbD i = false := by
        simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt255]
      simp [h255]
  · by_cases h8 : i < 8
    · have h0 : (0xffffffffffffff00#64 : W).getLsbD i = false := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have h255 : (255#64 : W).getLsbD i = true := by
        have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      simp [h0, h255]
    · have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt255 : 255 < 2 ^ i := by omega
      have hlt1 : 1 < 2 ^ i := by omega
      have h255 : (255#64 : W).getLsbD i = false := by
        simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt255]
      have h1 : (1#64 : W).getLsbD i = false := by
        simp [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt1]
      simp [h255, h1]

/-- Step 1 (`b000`, `pc = 0x0 → 0x32`): executes the prologue, saves `[rbx, r12, r13, r14, r15, rbp]`,
allocates the `64 B` local frame, spills `m` (`-16(%rbp)` = key `64`) and `n` (`-48(%rbp)` = key `96`),
and computes `r10 = (n ≤ 1073741823 ? 1 : 0)` and `rax = m`. -/
private theorem step_b000 {rc : NobleNative.Call} (hv : NobleNative.valid layout rc = true) :
    ∃ s1, Path layout rc 1 (NobleNative.entry rc) s1 ∧
      s1.pc = 0x32 ∧
      s1.ok = true ∧
      s1.returned = none ∧
      s1.heap = rc.heap0 ∧
      s1.r .rbp = rc.sp - w 48 ∧
      s1.r .rsp = rc.sp - w 112 ∧
      s1.r .r8 = rc.regs .rdi ∧
      s1.r .r9 = rc.regs .rsi ∧
      s1.r .rax = rc.regs .rdx ∧
      s1.r .r10 = BitVec.ofNat 64 (BitVec.ule (rc.regs .rcx) 0x3fffffff#64).toNat ∧
      s1.stack 8  = some (rc.regs .rbx) ∧
      s1.stack 16 = some (rc.regs .r12) ∧
      s1.stack 24 = some (rc.regs .r13) ∧
      s1.stack 32 = some (rc.regs .r14) ∧
      s1.stack 40 = some (rc.regs .r15) ∧
      s1.stack 48 = some (rc.regs .rbp) ∧
      s1.stack 64 = some (rc.regs .rdx) ∧
      s1.stack 96 = some (rc.regs .rcx) := by
  obtain ⟨h112, _, hlt⟩ := valid_sp_parts hv
  have h8 : (8 : W) = 8#64 := rfl
  have hd8  : rc.sp.toNat - (rc.sp - 8).toNat = 8 := by rw [show (8 : W) = w 8 from rfl, toNat_sub_small (by omega)]; omega
  have hd16 : rc.sp.toNat - (rc.sp - w 16).toNat = 16 := by rw [toNat_sub_small (by omega)]; omega
  have hd24 : rc.sp.toNat - (rc.sp - w 24).toNat = 24 := by rw [toNat_sub_small (by omega)]; omega
  have hd32 : rc.sp.toNat - (rc.sp - w 32).toNat = 32 := by rw [toNat_sub_small (by omega)]; omega
  have hd40 : rc.sp.toNat - (rc.sp - w 40).toNat = 40 := by rw [toNat_sub_small (by omega)]; omega
  have hd48 : rc.sp.toNat - (rc.sp - w 48).toNat = 48 := by rw [toNat_sub_small (by omega)]; omega
  have hsub1 : rc.sp - 8 - 8 = rc.sp - w 16 := sub_sub_w rc.sp 8 8
  have hsub2 : rc.sp - w 16 - 8 = rc.sp - w 24 := sub_sub_w rc.sp 16 8
  have hsub3 : rc.sp - w 24 - 8 = rc.sp - w 32 := sub_sub_w rc.sp 24 8
  have hsub4 : rc.sp - w 32 - 8 = rc.sp - w 40 := sub_sub_w rc.sp 32 8
  have hsub5 : rc.sp - w 40 - 8 = rc.sp - w 48 := sub_sub_w rc.sp 40 8
  have hsub6 : rc.sp - w 48 - 64#64 = rc.sp - w 112 := sub_sub_w rc.sp 48 64
  have hcond_ule : evalCond .ule (flagsOfSub (rc.regs .rcx) 0x3fffffff#64) =
      BitVec.ule (rc.regs .rcx) 0x3fffffff#64 := by
    simp only [evalCond, flagsOfSub, BitVec.ule]
    have hconst : (0x3fffffff#64 : W).toNat = 1073741823 := rfl
    rw [hconst]
    by_cases hlt' : (rc.regs .rcx).toNat < 1073741823
    · have hle : (rc.regs .rcx).toNat ≤ 1073741823 := by omega
      simp [hlt', hle]
    · by_cases heq : rc.regs .rcx = 0x3fffffff#64
      · rw [heq, hconst]; decide
      · have hne : (rc.regs .rcx == 0x3fffffff#64) = false := beq_eq_false_iff_ne.mpr heq
        have hgt : ¬ (rc.regs .rcx).toNat ≤ 1073741823 := by
          intro hle; exact heq (BitVec.eq_of_toNat_eq (by rw [hconst]; omega))
        simp [hlt', hne, hgt]
  let st0 : NobleNative.Cpu := { NobleNative.entry rc with pc := 0x32 }
  have htop48 : layout.top = 48 := rfl
  have hstep1 : NobleNative.step layout rc st0 (.reg (.pushReg .rbx)) =
      { st0 with r := updateReg rc.regs .rsp (rc.sp - 8),
                 stack := fun i => if i == 8 then some (rc.regs .rbx) else none } := by
    have hsp_r : rc.regs .rsp = rc.sp := rfl
    simp only [NobleNative.step, NobleNative.regOp, NobleNative.save, NobleNative.requireB,
      NobleNative.put, st0, NobleNative.entry, htop48, hsp_r, hd8]
    rfl
  have hstep2 : ∀ s : NobleNative.Cpu, s.ok = true → s.r .rsp = rc.sp - 8 →
      s.r .r12 = rc.regs .r12 →
      NobleNative.step layout rc s (.reg (.pushReg .r12)) =
      { s with r := updateReg s.r .rsp (rc.sp - w 16),
               stack := fun i => if i == 16 then some (rc.regs .r12) else s.stack i } := by
    intro s hok hrsp hr12
    simp only [NobleNative.step, NobleNative.regOp, NobleNative.save, NobleNative.requireB,
      NobleNative.put, hrsp, hr12, hsub1, hok, htop48, hd16]
    cases s; simp at hok; subst hok; rfl
  have hstep3 : ∀ s : NobleNative.Cpu, s.ok = true → s.r .rsp = rc.sp - w 16 →
      s.r .r13 = rc.regs .r13 →
      NobleNative.step layout rc s (.reg (.pushReg .r13)) =
      { s with r := updateReg s.r .rsp (rc.sp - w 24),
               stack := fun i => if i == 24 then some (rc.regs .r13) else s.stack i } := by
    intro s hok hrsp hr13
    simp only [NobleNative.step, NobleNative.regOp, NobleNative.save, NobleNative.requireB,
      NobleNative.put, hrsp, hr13, hsub2, hok, htop48, hd24]
    cases s; simp at hok; subst hok; rfl
  have hstep4 : ∀ s : NobleNative.Cpu, s.ok = true → s.r .rsp = rc.sp - w 24 →
      s.r .r14 = rc.regs .r14 →
      NobleNative.step layout rc s (.reg (.pushReg .r14)) =
      { s with r := updateReg s.r .rsp (rc.sp - w 32),
               stack := fun i => if i == 32 then some (rc.regs .r14) else s.stack i } := by
    intro s hok hrsp hr14
    simp only [NobleNative.step, NobleNative.regOp, NobleNative.save, NobleNative.requireB,
      NobleNative.put, hrsp, hr14, hsub3, hok, htop48, hd32]
    cases s; simp at hok; subst hok; rfl
  have hstep5 : ∀ s : NobleNative.Cpu, s.ok = true → s.r .rsp = rc.sp - w 32 →
      s.r .r15 = rc.regs .r15 →
      NobleNative.step layout rc s (.reg (.pushReg .r15)) =
      { s with r := updateReg s.r .rsp (rc.sp - w 40),
               stack := fun i => if i == 40 then some (rc.regs .r15) else s.stack i } := by
    intro s hok hrsp hr15
    simp only [NobleNative.step, NobleNative.regOp, NobleNative.save, NobleNative.requireB,
      NobleNative.put, hrsp, hr15, hsub4, hok, htop48, hd40]
    cases s; simp at hok; subst hok; rfl
  have hstep6 : ∀ s : NobleNative.Cpu, s.ok = true → s.r .rsp = rc.sp - w 40 →
      s.r .rbp = rc.regs .rbp →
      NobleNative.step layout rc s (.reg (.pushReg .rbp)) =
      { s with r := updateReg s.r .rsp (rc.sp - w 48),
               stack := fun i => if i == 48 then some (rc.regs .rbp) else s.stack i } := by
    intro s hok hrsp hrbp
    simp only [NobleNative.step, NobleNative.regOp, NobleNative.save, NobleNative.requireB,
      NobleNative.put, hrsp, hrbp, hsub5, hok, htop48, hd48]
    cases s; simp at hok; subst hok; rfl
  let rA : RegFile := fun q => match q with
    | .rsp => rc.sp - w 112 | .rbp => rc.sp - w 48
    | .r8 => rc.regs .rdi | .r9 => rc.regs .rsi
    | .rax => rc.regs .rdx
    | .r10 => BitVec.ofNat 64 (BitVec.ule (rc.regs .rcx) 0x3fffffff#64).toNat
    | _ => rc.regs q
  let stkA : Nat → Option W := fun i =>
    if i == 96 then some (rc.regs .rcx)
    else if i == 64 then some (rc.regs .rdx)
    else if i == 48 then some (rc.regs .rbp)
    else if i == 40 then some (rc.regs .r15)
    else if i == 32 then some (rc.regs .r14)
    else if i == 24 then some (rc.regs .r13)
    else if i == 16 then some (rc.regs .r12)
    else if i == 8  then some (rc.regs .rbx)
    else none
  have hcode : NobleNative.evalCode layout rc codeB000 (NobleNative.entry rc) =
      { pc := 0x32, r := rA, flags := some (flagsOfSub (rc.regs .rcx) 0x3fffffff#64),
        stack := stkA, heap := rc.heap0, returned := none, ok := true } := by
    have hev : NobleNative.evalCode layout rc codeB000 (NobleNative.entry rc) =
        codeB000.ops.foldl (NobleNative.step layout rc) st0 := rfl
    rw [hev]
    dsimp only [codeB000, List.foldl_cons, List.foldl_nil]
    rw [hstep1]
    rw [hstep2 _ rfl (by simp [updateReg]) (by simp [updateReg])]
    rw [hstep3 _ rfl (by simp [updateReg]) (by simp [updateReg])]
    rw [hstep4 _ rfl (by simp [updateReg]) (by simp [updateReg])]
    rw [hstep5 _ rfl (by simp [updateReg]) (by simp [updateReg])]
    rw [hstep6 _ rfl (by simp [updateReg]) (by simp [updateReg])]
    have hse64 : (0x40#8 : BitVec 8).signExtend 64 = 64#64 := rfl
    have hneg16 : (-(-16 : BitVec 64)).toNat = 16 := rfl
    have hneg48 : (-(-48 : BitVec 64)).toNat = 48 := rfl
    have hframe112 : layout.frame = 112 := rfl
    dsimp only [NobleNative.step, NobleNative.regOp, NobleNative.put, NobleNative.arith,
      NobleNative.save, NobleNative.requireB, NobleNative.readSlot, NobleNative.inFrame,
      NobleNative.Cpu.slot, evalAluOp, st0, NobleNative.entry]
    simp only [htop48, hframe112, hse64, hneg16, hneg48, hsub6, updateReg,
      beq_iff_eq, reduceCtorEq, Bool.true_and, Bool.and_true, Bool.not_false,
      Option.isNone_none, Option.isSome_some, Option.getD_some, ↓reduceIte, Nat.reduceAdd,
      Nat.reduceBEq, Nat.reduceMod]
    rw [hcond_ule, low8_setcc]
    congr 1
    · funext q; cases q <;> rfl
    · funext i; simp [stkA]
    · simp; decide
  let s1 : NobleNative.Cpu := NobleNative.tick layout rc 0 (NobleNative.entry rc)
  have hs1_eq : s1 = NobleNative.Cpu.mk 0x32 rA
      (some (flagsOfSub (rc.regs .rcx) 0x3fffffff#64)) stkA rc.heap0 none true := by
    simp only [s1, NobleNative.tick, atPC_b000, NobleNative.shrink, hcode]
    rfl
  have hadv : NobleNative.advance layout rc (NobleNative.entry rc) = some s1 := by
    simp only [NobleNative.advance, NobleNative.entry, Option.isNone_none, Bool.true_and]
    change (if s1.ok = true then some s1 else none) = some s1
    rw [hs1_eq]; rfl
  refine ⟨s1, Path.step hadv, ?_⟩
  rw [hs1_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Final epilogue step (`b18c`, `pc = 0x18c → returned`): loads return value from `stack 112`,
pops `[rbp, r15, r14, r13, r12, rbx]`, restores `rsp = a.sp + 8`, and returns to
`readMem64Le a.stackMem0 a.sp`. -/
private theorem step_b18c {a : Call} {space : Nat} {s : NobleNative.Cpu} {rv : W}
    (hv : NobleNative.valid layout (toCall space a) = true)
    (hpc : s.pc = 0x18c) (hf : FrameInv a s) (hrc : s.stack 112 = some rv) :
    ∃ u, Path layout (toCall space a) 1 s u ∧
      u.ok = true ∧
      u.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      u.r .rax = rv ∧
      u.heap = s.heap ∧
      restored a u = true := by
  let rc := toCall space a
  obtain ⟨h112, _, hlt⟩ := valid_sp_parts hv
  have hsp_eq : rc.sp = a.sp := rfl
  rw [hsp_eq] at h112 hlt
  have hadd64 : a.sp - w 112 + 64#64 = a.sp - w 48 := sub_add_w a.sp 112 64 (by decide)
  have hadd48 : a.sp - w 48 + 8 = a.sp - w 40 := sub_add_w a.sp 48 8 (by decide)
  have hadd40 : a.sp - w 40 + 8 = a.sp - w 32 := sub_add_w a.sp 40 8 (by decide)
  have hadd32 : a.sp - w 32 + 8 = a.sp - w 24 := sub_add_w a.sp 32 8 (by decide)
  have hadd24 : a.sp - w 24 + 8 = a.sp - w 16 := sub_add_w a.sp 24 8 (by decide)
  have hadd16 : a.sp - w 16 + 8 = a.sp - w 8  := sub_add_w a.sp 16 8 (by decide)
  have hadd8  : a.sp - w 8  + 8 = a.sp := by
    have := sub_add_w a.sp 8 8 (by decide); simpa [w] using this
  have hd48 : a.sp.toNat - (a.sp - w 48).toNat = 48 := by rw [toNat_sub_small (by omega)]; omega
  have hd40 : a.sp.toNat - (a.sp - w 40).toNat = 40 := by rw [toNat_sub_small (by omega)]; omega
  have hd32 : a.sp.toNat - (a.sp - w 32).toNat = 32 := by rw [toNat_sub_small (by omega)]; omega
  have hd24 : a.sp.toNat - (a.sp - w 24).toNat = 24 := by rw [toNat_sub_small (by omega)]; omega
  have hd16 : a.sp.toNat - (a.sp - w 16).toNat = 16 := by rw [toNat_sub_small (by omega)]; omega
  have hd8  : a.sp.toNat - (a.sp - w 8).toNat  = 8  := by rw [toNat_sub_small (by omega)]; omega
  have hse64 : (0x40#8 : BitVec 8).signExtend 64 = 64#64 := rfl
  have hneg64 : (-(-64 : BitVec 64)).toNat = 64 := rfl
  obtain ⟨hok, hlive, hrbp, hrsp, hs8, hs16, hs24, hs32, hs40, hs48, _, _⟩ := hf
  have htop48 : layout.top = 48 := rfl
  have hframe112 : layout.frame = 112 := rfl
  have hpop : ∀ (q : Gpr) (d : Nat) (curRsp nxtRsp v : W) {t : NobleNative.Cpu},
      t.ok = true → t.r .rsp = curRsp → a.sp.toNat - curRsp.toNat = d →
      curRsp + 8 = nxtRsp → t.stack d = some v → (8 ≤ d ∧ d ≤ 48 ∧ d % 8 = 0) →
      NobleNative.step layout rc t (.reg (.popReg q)) =
      { t with r := updateReg (updateReg t.r .rsp nxtRsp) q v } := by
    intro q d curRsp nxtRsp v t ht hr htD hadd hstk hd
    have hsp_rc : rc.sp = a.sp := rfl
    simp only [NobleNative.step, NobleNative.regOp, NobleNative.requireB, NobleNative.put,
      hsp_rc, hr, htD, hadd, hstk, Option.getD_some, ht, Bool.true_and, htop48]
    simp [hd.1, hd.2.1, hd.2.2]
  have hcode : NobleNative.evalCode layout rc codeB18c s =
      { s with
        pc := 0x19f,
        flags := none,
        r := updateReg (updateReg (updateReg (updateReg (updateReg (updateReg (updateReg
               (updateReg (updateReg (updateReg (updateReg (updateReg (updateReg (updateReg
               (updateReg s.r .rax rv) .rsp (a.sp - w 48))
               .rsp (a.sp - w 40)) .rbp (a.regs .rbp))
               .rsp (a.sp - w 32)) .r15 (a.regs .r15))
               .rsp (a.sp - w 24)) .r14 (a.regs .r14))
               .rsp (a.sp - w 16)) .r13 (a.regs .r13))
               .rsp (a.sp - w 8))  .r12 (a.regs .r12))
               .rsp a.sp)          .rbx (a.regs .rbx))
               .rsp (a.sp + 8),
        returned := some (readMem64Le a.stackMem0 a.sp),
        ok := true } := by
    dsimp only [codeB18c, NobleNative.evalCode, List.foldl_cons, List.foldl_nil]
    have hs_ld : NobleNative.step layout rc {s with pc := 0x19f} (.load false .rax ⟨.rbp, none, (-64 : BitVec 64)⟩) =
        { s with pc := 0x19f, r := updateReg s.r .rax rv } := by
      simp only [NobleNative.step, NobleNative.put, NobleNative.readSlot, NobleNative.requireB,
        NobleNative.inFrame, NobleNative.Cpu.slot, htop48, hframe112, hsp_eq, hok, hrbp, hrsp,
        hneg64, Nat.reduceAdd, hrc, Option.isNone_none, Bool.not_false, beq_self_eq_true,
        Option.isSome_some, Option.getD_some, ↓reduceIte, Bool.true_and, Bool.and_true]
      rfl
    rw [hs_ld]
    have hs_add : NobleNative.step layout rc { s with pc := 0x19f, r := updateReg s.r .rax rv }
        (.reg (.aluRI8 .add .rsp 0x40#8)) =
        { s with pc := 0x19f, flags := none, r := updateReg (updateReg s.r .rax rv) .rsp (a.sp - w 48) } := by
      simp only [NobleNative.step, NobleNative.regOp, NobleNative.arith, NobleNative.put,
        evalAluOp, hse64, updateReg_ne _ _ (by decide : Gpr.rsp ≠ Gpr.rax), hrsp, hadd64]
    rw [hs_add]
    let r0 := updateReg (updateReg s.r .rax rv) .rsp (a.sp - w 48)
    let r1 := updateReg (updateReg r0 .rsp (a.sp - w 40)) .rbp (a.regs .rbp)
    let r2 := updateReg (updateReg r1 .rsp (a.sp - w 32)) .r15 (a.regs .r15)
    let r3 := updateReg (updateReg r2 .rsp (a.sp - w 24)) .r14 (a.regs .r14)
    let r4 := updateReg (updateReg r3 .rsp (a.sp - w 16)) .r13 (a.regs .r13)
    let r5 := updateReg (updateReg r4 .rsp (a.sp - w 8))  .r12 (a.regs .r12)
    have hp1 := hpop .rbp 48 (a.sp - w 48) (a.sp - w 40) (a.regs .rbp)
      (t := { s with pc := 0x19f, flags := none, r := r0 })
      hok (by simp [r0]) hd48 hadd48 hs48 (by decide)
    rw [hp1]
    have hp2 := hpop .r15 40 (a.sp - w 40) (a.sp - w 32) (a.regs .r15)
      (t := { s with pc := 0x19f, flags := none, r := r1 })
      hok (by simp [r1, updateReg]) hd40 hadd40 hs40 (by decide)
    change NobleNative.step layout rc (NobleNative.step layout rc (NobleNative.step layout rc
      (NobleNative.step layout rc (NobleNative.step layout rc (NobleNative.step layout rc
      { s with pc := 0x19f, flags := none, r := r1 } (.reg (.popReg .r15)))
      (.reg (.popReg .r14))) (.reg (.popReg .r13))) (.reg (.popReg .r12))) (.reg (.popReg .rbx))) (.reg .ret) = _
    rw [hp2]
    have hp3 := hpop .r14 32 (a.sp - w 32) (a.sp - w 24) (a.regs .r14)
      (t := { s with pc := 0x19f, flags := none, r := r2 })
      hok (by simp [r2, updateReg]) hd32 hadd32 hs32 (by decide)
    change NobleNative.step layout rc (NobleNative.step layout rc (NobleNative.step layout rc
      (NobleNative.step layout rc (NobleNative.step layout rc
      { s with pc := 0x19f, flags := none, r := r2 } (.reg (.popReg .r14)))
      (.reg (.popReg .r13))) (.reg (.popReg .r12))) (.reg (.popReg .rbx))) (.reg .ret) = _
    rw [hp3]
    have hp4 := hpop .r13 24 (a.sp - w 24) (a.sp - w 16) (a.regs .r13)
      (t := { s with pc := 0x19f, flags := none, r := r3 })
      hok (by simp [r3, updateReg]) hd24 hadd24 hs24 (by decide)
    change NobleNative.step layout rc (NobleNative.step layout rc (NobleNative.step layout rc
      (NobleNative.step layout rc
      { s with pc := 0x19f, flags := none, r := r3 } (.reg (.popReg .r13)))
      (.reg (.popReg .r12))) (.reg (.popReg .rbx))) (.reg .ret) = _
    rw [hp4]
    have hp5 := hpop .r12 16 (a.sp - w 16) (a.sp - w 8) (a.regs .r12)
      (t := { s with pc := 0x19f, flags := none, r := r4 })
      hok (by simp [r4, updateReg]) hd16 hadd16 hs16 (by decide)
    change NobleNative.step layout rc (NobleNative.step layout rc (NobleNative.step layout rc
      { s with pc := 0x19f, flags := none, r := r4 } (.reg (.popReg .r12)))
      (.reg (.popReg .rbx))) (.reg .ret) = _
    rw [hp5]
    have hp6 := hpop .rbx 8 (a.sp - w 8) a.sp (a.regs .rbx)
      (t := { s with pc := 0x19f, flags := none, r := r5 })
      hok (by simp [r5, updateReg]) hd8 hadd8 hs8 (by decide)
    change NobleNative.step layout rc (NobleNative.step layout rc
      { s with pc := 0x19f, flags := none, r := r5 } (.reg (.popReg .rbx))) (.reg .ret) = _
    rw [hp6]
    simp only [NobleNative.step, NobleNative.regOp, NobleNative.put, hsp_eq, hok,
      show rc.stackMem0 = a.stackMem0 from rfl, updateReg_ne _ _ (by decide : Gpr.rsp ≠ Gpr.rbx),
      updateReg_eq, beq_self_eq_true, Bool.and_true]
    rfl
  let u := NobleNative.tick layout rc 0x18c s
  have hu_eq : u = NobleNative.evalCode layout rc codeB18c s := by
    simp only [u, NobleNative.tick, atPC_b18c, NobleNative.shrink, hcode]
    rfl
  rw [hcode] at hu_eq
  have hadv : NobleNative.advance layout rc s = some u := by
    simp only [NobleNative.advance, hok, hlive, Option.isNone_none, hpc, Bool.true_and, u]
    rw [show NobleNative.tick layout rc 0x18c s = u from rfl, hu_eq]
    rfl
  refine ⟨u, Path.step hadv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hu_eq]
  · rw [hu_eq]
  · rw [hu_eq]; simp [updateReg]
  · rw [hu_eq]
  · rw [hu_eq]; simp [restored, updateReg]

/-! ## 4. Verified Symbolic Runs for Every Control-Flow Segment (`b032..b188`) -/

/-- Exact symbolic output of `symRun` on the admission-refusal path (`0x32 → 0x18c`, 1 frag). -/
private def stReject : St :=
  match symRun layout scalarCodes [64, 96] [] [] 1 (NobleNative.Sym.start 0x32 [true]) with
  | .ok S => S
  | .fail _ => NobleNative.Sym.start 0 []

private theorem sym_reject_ok :
    symRun layout scalarCodes [64, 96] [] [] 1 (NobleNative.Sym.start 0x32 [true]) = .ok stReject ∧
    stReject.pc = 0x18c ∧
    stReject.writes = [] ∧
    lookup 112 stReject.stack = some (.lit 0xffffffffffffffff#64) ∧
    lookup 8 stReject.stack = none ∧ lookup 16 stReject.stack = none ∧
    lookup 24 stReject.stack = none ∧ lookup 32 stReject.stack = none ∧
    lookup 40 stReject.stack = none ∧ lookup 48 stReject.stack = none ∧
    lookup 64 stReject.stack = none ∧ lookup 96 stReject.stack = none := by
  decide +kernel

/-- Exact symbolic output of `symRun` on the `m = 0` fast path (`0x32 → 0x5a → 0x65 → 0x18c`, 3 frags). -/
private def stMZero : St :=
  match symRun layout scalarCodes [64, 96] [] [] 3 (NobleNative.Sym.start 0x32 [false, false]) with
  | .ok S => S
  | .fail _ => NobleNative.Sym.start 0 []

private theorem sym_mzero_ok :
    symRun layout scalarCodes [64, 96] [] [] 3 (NobleNative.Sym.start 0x32 [false, false]) = .ok stMZero ∧
    stMZero.pc = 0x18c ∧
    stMZero.writes = [] ∧
    lookup 112 stMZero.stack = some (.slot 96) ∧
    lookup 8 stMZero.stack = none ∧ lookup 16 stMZero.stack = none ∧
    lookup 24 stMZero.stack = none ∧ lookup 32 stMZero.stack = none ∧
    lookup 40 stMZero.stack = none ∧ lookup 48 stMZero.stack = none ∧
    lookup 64 stMZero.stack = none ∧ lookup 96 stMZero.stack = none := by
  decide +kernel

/-- Exact symbolic output of `symRun` entering the seed loop (`0x32 → 0x5a → 0x72 → 0x97`, 3 frags). -/
private def enterSeedLoads : List (E × Nat) :=
  [(.reg .r8, 8), (.alu .add (.reg .r8) (.lit 8#64), 8)]

private def stEnterSeed : St :=
  match symRun layout scalarCodes [64, 96] enterSeedLoads [] 3 (NobleNative.Sym.start 0x32 [false, true]) with
  | .ok S => S
  | .fail _ => NobleNative.Sym.start 0 []

private theorem sym_enter_seed_ok :
    symRun layout scalarCodes [64, 96] enterSeedLoads [] 3 (NobleNative.Sym.start 0x32 [false, true]) = .ok stEnterSeed ∧
    stEnterSeed.pc = 0x97 ∧
    stEnterSeed.writes = [] ∧
    stEnterSeed.regs.r8 = .lit 0#64 ∧
    stEnterSeed.regs.r14 = .alu .add (.reg .r8) (.lit 16#64) ∧
    lookup 80 stEnterSeed.stack = some (.alu .add (.reg .r9) (.val 0)) ∧
    lookup 104 stEnterSeed.stack = some (.alu .add (.reg .r9) (.val 1)) ∧
    lookup 8 stEnterSeed.stack = none ∧ lookup 16 stEnterSeed.stack = none ∧
    lookup 24 stEnterSeed.stack = none ∧ lookup 32 stEnterSeed.stack = none ∧
    lookup 40 stEnterSeed.stack = none ∧ lookup 48 stEnterSeed.stack = none ∧
    lookup 64 stEnterSeed.stack = none ∧ lookup 96 stEnterSeed.stack = none := by
  decide +kernel

/-- Exact symbolic output of one seed loop iteration (`0x97 → 0xa4 → 0xb6 → 0x97`, 3 frags). -/
private def seedStores : List (E × Nat) :=
  [(.alu .add (.reg .r14) (.shift .shl (.reg .r8) 2), 4)]

private def stSeedStep : St :=
  match symRun layout scalarCodes [64] [] seedStores 3 (NobleNative.Sym.start 0x97 [false]) with
  | .ok S => S
  | .fail _ => NobleNative.Sym.start 0 []

private theorem sym_seed_step_ok :
    symRun layout scalarCodes [64] [] seedStores 3 (NobleNative.Sym.start 0x97 [false]) = .ok stSeedStep ∧
    stSeedStep.pc = 0x97 ∧
    stSeedStep.regs.r8 = .alu .add (.reg .r8) (.lit 1#64) ∧
    stSeedStep.regs.r14 = .reg .r14 ∧
    stSeedStep.writes = [(0, .alu .add (.reg .r8) (.lit 1#64), 4)] ∧
    stSeedStep.stack = [] := by
  decide +kernel

/-- Exact symbolic output of seed loop exit + outer init (`0x97 → 0xbe → 0xca`, 2 frags). -/
private def stSeedExit : St :=
  match symRun layout scalarCodes [64] [] [] 2 (NobleNative.Sym.start 0x97 [true]) with
  | .ok S => S
  | .fail _ => NobleNative.Sym.start 0 []

private theorem sym_seed_exit_ok :
    symRun layout scalarCodes [64] [] [] 2 (NobleNative.Sym.start 0x97 [true]) = .ok stSeedExit ∧
    stSeedExit.pc = 0xca ∧
    stSeedExit.regs.r14 = .reg .r14 ∧
    stSeedExit.regs.r15 = .lit 0#64 ∧
    stSeedExit.regs.r13 = .lit 0#64 ∧
    stSeedExit.writes = [] ∧
    lookup 88 stSeedExit.stack = some (.lit 0#64) ∧
    lookup 8 stSeedExit.stack = none ∧ lookup 16 stSeedExit.stack = none ∧
    lookup 24 stSeedExit.stack = none ∧ lookup 32 stSeedExit.stack = none ∧
    lookup 40 stSeedExit.stack = none ∧ lookup 48 stSeedExit.stack = none ∧
    lookup 64 stSeedExit.stack = none ∧ lookup 80 stSeedExit.stack = none ∧
    lookup 96 stSeedExit.stack = none ∧ lookup 104 stSeedExit.stack = none := by
  decide +kernel

/-- Exact symbolic output of outer loop entry (`0xca → 0xdb → 0xfd`, 2 frags). -/
private def outerEnterLoads : List (E × Nat) :=
  [(.alu .add (.slot 104) (.slot 88), 1)]

private def stOuterEnter : St :=
  match symRun layout scalarCodes [88, 96, 104] outerEnterLoads [] 2 (NobleNative.Sym.start 0xca [false]) with
  | .ok S => S
  | .fail _ => NobleNative.Sym.start 0 []

private theorem sym_outer_enter_ok :
    symRun layout scalarCodes [88, 96, 104] outerEnterLoads [] 2 (NobleNative.Sym.start 0xca [false]) = .ok stOuterEnter ∧
    stOuterEnter.pc = 0xfd ∧
    stOuterEnter.regs.r9 = .lit 0#64 ∧
    stOuterEnter.regs.r14 = .reg .r14 ∧
    stOuterEnter.regs.r15 = .slot 88 ∧
    stOuterEnter.regs.r13 = .alu .add (.slot 88) (.lit 1#64) ∧
    stOuterEnter.writes = [] ∧
    lookup 72 stOuterEnter.stack = some (.val 0) ∧
    lookup 8 stOuterEnter.stack = none ∧ lookup 16 stOuterEnter.stack = none ∧
    lookup 24 stOuterEnter.stack = none ∧ lookup 32 stOuterEnter.stack = none ∧
    lookup 40 stOuterEnter.stack = none ∧ lookup 48 stOuterEnter.stack = none ∧
    lookup 64 stOuterEnter.stack = none ∧ lookup 80 stOuterEnter.stack = none ∧
    lookup 88 stOuterEnter.stack = none ∧ lookup 96 stOuterEnter.stack = none ∧
    lookup 104 stOuterEnter.stack = none := by
  decide +kernel

/-- Exact symbolic outputs of the 4 branch combinations of one inner loop iteration (`0xfd → 0xfd`). -/
private def innerLoads : List (E × Nat) :=
  [(.alu .add (.reg .r14) (.shift .shl (.reg .r9) 2), 4),
   (.alu .add (.slot 80) (.reg .r9), 1)]

private def innerStores : List (E × Nat) :=
  [(.alu .add (.reg .r14) (.shift .shl (.reg .r9) 2), 4)]

private def innerCostE : E :=
  .alu .bxor (.low8 (.setsub .eq (.val 1) (.slot 72) (.reg .rax))) (.lit 1#64)

private def innerDelE : E := .alu .add (.val 0) (.lit 1#64)
private def innerInsE : E := .alu .add (.reg .r13) (.lit 1#64)
private def innerRepE : E := .alu .add (.reg .r15) innerCostE

private theorem stReject_obls :
    stReject.obls = [
      .cond .eq (.test (.alu .band (.reg .r10)
        (.low8 (.setsub .ule (.reg .rax) (.slot 96) (.reg .rax))))) true] :=
  rfl

private theorem stMZero_obls :
    stMZero.obls = [
      .cond .eq (.test (.alu .band (.reg .r10)
        (.low8 (.setsub .ule (.reg .rax) (.slot 96) (.reg .rax))))) false,
      .cond .ne (.sub (.slot 64) (.lit 0#64)) false] :=
  rfl

private theorem stEnterSeed_obls :
    stEnterSeed.obls = [
      .cond .eq (.test (.alu .band (.reg .r10)
        (.low8 (.setsub .ule (.reg .rax) (.slot 96) (.reg .rax))))) false,
      .cond .ne (.sub (.slot 64) (.lit 0#64)) true] :=
  rfl

private theorem stSeedStep_obls :
    stSeedStep.obls = [.cond .uge (.sub (.reg .r8) (.slot 64)) false] :=
  rfl

private theorem stSeedExit_obls :
    stSeedExit.obls = [.cond .uge (.sub (.reg .r8) (.slot 64)) true] :=
  rfl

private theorem stOuterEnter_obls :
    stOuterEnter.obls = [.cond .uge (.sub (.slot 88) (.slot 96)) false] :=
  rfl

/-- Branch 1: `ins < del` (`dec1 = false`), `rep < ins` (`dec2 = false`) → `best = rep`, 8 frags. -/
private def stInnerFF : St :=
  match symRun layout scalarCodes [64, 72, 80] innerLoads innerStores 8
      (NobleNative.Sym.start 0xfd [false, false, false]) with
  | .ok S => S | .fail _ => NobleNative.Sym.start 0 []

/-- Branch 2: `ins < del` (`dec1 = false`), `rep ≥ ins` (`dec2 = true`) → `best = ins`, 7 frags. -/
private def stInnerFT : St :=
  match symRun layout scalarCodes [64, 72, 80] innerLoads innerStores 7
      (NobleNative.Sym.start 0xfd [false, false, true]) with
  | .ok S => S | .fail _ => NobleNative.Sym.start 0 []

/-- Branch 3: `ins ≥ del` (`dec1 = true`), `rep < del` (`dec2 = false`) → `best = rep`, 7 frags. -/
private def stInnerTF : St :=
  match symRun layout scalarCodes [64, 72, 80] innerLoads innerStores 7
      (NobleNative.Sym.start 0xfd [false, true, false]) with
  | .ok S => S | .fail _ => NobleNative.Sym.start 0 []

/-- Branch 4: `ins ≥ del` (`dec1 = true`), `rep ≥ del` (`dec2 = true`) → `best = del`, 6 frags. -/
private def stInnerTT : St :=
  match symRun layout scalarCodes [64, 72, 80] innerLoads innerStores 6
      (NobleNative.Sym.start 0xfd [false, true, true]) with
  | .ok S => S | .fail _ => NobleNative.Sym.start 0 []

private theorem sym_inner_FF_ok :
    symRun layout scalarCodes [64, 72, 80] innerLoads innerStores 8
      (NobleNative.Sym.start 0xfd [false, false, false]) = .ok stInnerFF ∧
    stInnerFF.pc = 0xfd ∧
    stInnerFF.regs.r9 = .alu .add (.reg .r9) (.lit 1#64) ∧
    stInnerFF.regs.r14 = .reg .r14 ∧
    stInnerFF.regs.r15 = .val 0 ∧
    lookup 8 stInnerFF.stack = none ∧ lookup 16 stInnerFF.stack = none ∧
    lookup 24 stInnerFF.stack = none ∧ lookup 32 stInnerFF.stack = none ∧
    lookup 40 stInnerFF.stack = none ∧ lookup 48 stInnerFF.stack = none ∧
    lookup 64 stInnerFF.stack = none ∧ lookup 72 stInnerFF.stack = none ∧
    lookup 80 stInnerFF.stack = none ∧ lookup 88 stInnerFF.stack = none ∧
    lookup 96 stInnerFF.stack = none ∧ lookup 104 stInnerFF.stack = none := by
  decide +kernel

private theorem sym_inner_FT_ok :
    symRun layout scalarCodes [64, 72, 80] innerLoads innerStores 7
      (NobleNative.Sym.start 0xfd [false, false, true]) = .ok stInnerFT ∧
    stInnerFT.pc = 0xfd ∧
    stInnerFT.regs.r9 = .alu .add (.reg .r9) (.lit 1#64) ∧
    stInnerFT.regs.r14 = .reg .r14 ∧
    stInnerFT.regs.r15 = .val 0 ∧
    lookup 8 stInnerFT.stack = none ∧ lookup 16 stInnerFT.stack = none ∧
    lookup 24 stInnerFT.stack = none ∧ lookup 32 stInnerFT.stack = none ∧
    lookup 40 stInnerFT.stack = none ∧ lookup 48 stInnerFT.stack = none ∧
    lookup 64 stInnerFT.stack = none ∧ lookup 72 stInnerFT.stack = none ∧
    lookup 80 stInnerFT.stack = none ∧ lookup 88 stInnerFT.stack = none ∧
    lookup 96 stInnerFT.stack = none ∧ lookup 104 stInnerFT.stack = none := by
  decide +kernel

private theorem sym_inner_TF_ok :
    symRun layout scalarCodes [64, 72, 80] innerLoads innerStores 7
      (NobleNative.Sym.start 0xfd [false, true, false]) = .ok stInnerTF ∧
    stInnerTF.pc = 0xfd ∧
    stInnerTF.regs.r9 = .alu .add (.reg .r9) (.lit 1#64) ∧
    stInnerTF.regs.r14 = .reg .r14 ∧
    stInnerTF.regs.r15 = .val 0 ∧
    lookup 8 stInnerTF.stack = none ∧ lookup 16 stInnerTF.stack = none ∧
    lookup 24 stInnerTF.stack = none ∧ lookup 32 stInnerTF.stack = none ∧
    lookup 40 stInnerTF.stack = none ∧ lookup 48 stInnerTF.stack = none ∧
    lookup 64 stInnerTF.stack = none ∧ lookup 72 stInnerTF.stack = none ∧
    lookup 80 stInnerTF.stack = none ∧ lookup 88 stInnerTF.stack = none ∧
    lookup 96 stInnerTF.stack = none ∧ lookup 104 stInnerTF.stack = none := by
  decide +kernel

private theorem sym_inner_TT_ok :
    symRun layout scalarCodes [64, 72, 80] innerLoads innerStores 6
      (NobleNative.Sym.start 0xfd [false, true, true]) = .ok stInnerTT ∧
    stInnerTT.pc = 0xfd ∧
    stInnerTT.regs.r9 = .alu .add (.reg .r9) (.lit 1#64) ∧
    stInnerTT.regs.r14 = .reg .r14 ∧
    stInnerTT.regs.r15 = .val 0 ∧
    lookup 8 stInnerTT.stack = none ∧ lookup 16 stInnerTT.stack = none ∧
    lookup 24 stInnerTT.stack = none ∧ lookup 32 stInnerTT.stack = none ∧
    lookup 40 stInnerTT.stack = none ∧ lookup 48 stInnerTT.stack = none ∧
    lookup 64 stInnerTT.stack = none ∧ lookup 72 stInnerTT.stack = none ∧
    lookup 80 stInnerTT.stack = none ∧ lookup 88 stInnerTT.stack = none ∧
    lookup 96 stInnerTT.stack = none ∧ lookup 104 stInnerTT.stack = none := by
  decide +kernel

private theorem stInnerFF_obls :
    stInnerFF.obls = [
      .cond .uge (.sub (.reg .r9) (.slot 64)) false,
      .cond .uge (.sub innerInsE innerDelE) false,
      .cond .uge (.sub innerRepE innerInsE) false] ∧
    stInnerFF.regs.r13 = innerRepE ∧ stInnerFF.writes = [(0, innerRepE, 4)] :=
  ⟨rfl, rfl, rfl⟩

private theorem stInnerFT_obls :
    stInnerFT.obls = [
      .cond .uge (.sub (.reg .r9) (.slot 64)) false,
      .cond .uge (.sub innerInsE innerDelE) false,
      .cond .uge (.sub innerRepE innerInsE) true] ∧
    stInnerFT.regs.r13 = innerInsE ∧ stInnerFT.writes = [(0, innerInsE, 4)] :=
  ⟨rfl, rfl, rfl⟩

private theorem stInnerTF_obls :
    stInnerTF.obls = [
      .cond .uge (.sub (.reg .r9) (.slot 64)) false,
      .cond .uge (.sub innerInsE innerDelE) true,
      .cond .uge (.sub innerRepE innerDelE) false] ∧
    stInnerTF.regs.r13 = innerRepE ∧ stInnerTF.writes = [(0, innerRepE, 4)] :=
  ⟨rfl, rfl, rfl⟩

private theorem stInnerTT_obls :
    stInnerTT.obls = [
      .cond .uge (.sub (.reg .r9) (.slot 64)) false,
      .cond .uge (.sub innerInsE innerDelE) true,
      .cond .uge (.sub innerRepE innerDelE) true] ∧
    stInnerTT.regs.r13 = innerDelE ∧ stInnerTT.writes = [(0, innerDelE, 4)] :=
  ⟨rfl, rfl, rfl⟩

/-- Exact symbolic output of outer latch (`0xfd → 0x178 → 0xca`, 2 frags). -/
private def stOuterLatch : St :=
  match symRun layout scalarCodes [64, 88] [] [] 2 (NobleNative.Sym.start 0xfd [true]) with
  | .ok S => S | .fail _ => NobleNative.Sym.start 0 []

private theorem sym_outer_latch_ok :
    symRun layout scalarCodes [64, 88] [] [] 2 (NobleNative.Sym.start 0xfd [true]) = .ok stOuterLatch ∧
    stOuterLatch.pc = 0xca ∧
    stOuterLatch.regs.r14 = .reg .r14 ∧
    stOuterLatch.regs.r13 = .reg .r13 ∧
    stOuterLatch.writes = [] ∧
    lookup 88 stOuterLatch.stack = some (.alu .add (.slot 88) (.lit 1#64)) ∧
    lookup 8 stOuterLatch.stack = none ∧ lookup 16 stOuterLatch.stack = none ∧
    lookup 24 stOuterLatch.stack = none ∧ lookup 32 stOuterLatch.stack = none ∧
    lookup 40 stOuterLatch.stack = none ∧ lookup 48 stOuterLatch.stack = none ∧
    lookup 64 stOuterLatch.stack = none ∧ lookup 80 stOuterLatch.stack = none ∧
    lookup 96 stOuterLatch.stack = none ∧ lookup 104 stOuterLatch.stack = none := by
  decide +kernel

/-- Exact symbolic output of outer exit (`0xca → 0x188 → 0x18c`, 2 frags). -/
private def stOuterExit : St :=
  match symRun layout scalarCodes [88, 96] [] [] 2 (NobleNative.Sym.start 0xca [true]) with
  | .ok S => S | .fail _ => NobleNative.Sym.start 0 []

private theorem sym_outer_exit_ok :
    symRun layout scalarCodes [88, 96] [] [] 2 (NobleNative.Sym.start 0xca [true]) = .ok stOuterExit ∧
    stOuterExit.pc = 0x18c ∧
    stOuterExit.writes = [] ∧
    lookup 112 stOuterExit.stack = some (.reg .r13) ∧
    lookup 8 stOuterExit.stack = none ∧ lookup 16 stOuterExit.stack = none ∧
    lookup 24 stOuterExit.stack = none ∧ lookup 32 stOuterExit.stack = none ∧
    lookup 40 stOuterExit.stack = none ∧ lookup 48 stOuterExit.stack = none ∧
    lookup 64 stOuterExit.stack = none ∧ lookup 96 stOuterExit.stack = none := by
  decide +kernel

private theorem stOuterLatch_obls :
    stOuterLatch.obls = [.cond .uge (.sub (.reg .r9) (.slot 64)) true] :=
  rfl

private theorem stOuterExit_obls :
    stOuterExit.obls = [.cond .uge (.sub (.slot 88) (.slot 96)) true] :=
  rfl

/-! ## 5. Arithmetic & Condition Lemmas -/

private theorem evalCond_uge_w {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    evalCond .uge (flagsOfSub (w x) (w y)) = decide (y ≤ x) := by
  simp only [evalCond, flagsOfSub, w_toNat x hx, w_toNat y hy]
  by_cases h : x < y
  · simp [h, show ¬ (y ≤ x) by omega]
  · simp [h, show y ≤ x by omega]

private theorem evalCond_eq_w {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    evalCond .eq (flagsOfSub (w x) (w y)) = decide (x = y) := by
  simp only [evalCond, flagsOfSub]
  by_cases h : x = y
  · subst h; simp
  · have hne : w x ≠ w y := by
      intro heq
      have := congrArg BitVec.toNat heq
      rw [w_toNat x hx, w_toNat y hy] at this
      exact h this
    simp [h, beq_eq_false_iff_ne.mpr hne]

private theorem evalCond_ne_w {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    evalCond .ne (flagsOfSub (w x) (w y)) = decide (x ≠ y) := by
  simp only [evalCond, flagsOfSub]
  by_cases h : x = y
  · subst h; simp
  · have hne : w x ≠ w y := by
      intro heq
      have := congrArg BitVec.toNat heq
      rw [w_toNat x hx, w_toNat y hy] at this
      exact h this
    simp [h, beq_eq_false_iff_ne.mpr hne]

private theorem evalCond_test_eq_zero (v : W) :
    evalCond .eq (flagsOfTest v) = (v == 0#64) := rfl

private theorem evalCond_ule_w {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    evalCond .ule (flagsOfSub (w x) (w y)) = decide (x ≤ y) := by
  simp only [evalCond, flagsOfSub, w_toNat x hx, w_toNat y hy]
  by_cases hlt : x < y
  · simp [hlt, show x ≤ y by omega]
  · by_cases heq : x = y
    · subst heq; simp
    · have hne : w x ≠ w y := by
        intro he
        have := congrArg BitVec.toNat he
        rw [w_toNat x hx, w_toNat y hy] at this
        exact heq this
      simp [hlt, beq_eq_false_iff_ne.mpr hne, show ¬ (x ≤ y) by omega]

private theorem shl2_w {k : Nat} (hk : 4 * k < 2 ^ 64) :
    evalShiftOp .shl (w k) 2 = w (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalShiftOp, BitVec.toNat_shiftLeft, w_toNat k (by omega), w_toNat (4 * k) hk,
    show 2 % 64 = 2 from rfl, Nat.shiftLeft_eq]
  rw [show 2 ^ 2 = 4 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt hk]

private theorem add_w_eq {x y : Nat} : w x + w y = w (x + y) := by
  simp [w, BitVec.ofNat_add]

private theorem u8_w_eq (b : UInt8) : b.toBitVec.setWidth 64 = w b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 256 := b.toBitVec.isLt
  simp [w, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show b.toNat < 2 ^ 64 by omega)]

private theorem cost_word_eval (oldRax : W) (xb yb : UInt8) :
    (((oldRax &&& 0xffffffffffffff00) |||
      BitVec.ofNat 64 (evalCond .eq (flagsOfSub (w xb.toNat) (w yb.toNat))).toNat) &&& 255) ^^^ 1#64 =
      w (cost xb yb) := by
  rw [low8_setcc]
  have hxb : xb.toNat < 2 ^ 64 := Nat.lt_trans xb.toBitVec.isLt (by decide)
  have hyb : yb.toNat < 2 ^ 64 := Nat.lt_trans yb.toBitVec.isLt (by decide)
  rw [evalCond_eq_w hxb hyb]
  by_cases he : xb = yb
  · subst he
    simp [cost]
  · have hne : xb.toNat ≠ yb.toNat := fun h => he (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    simp [cost, he, hne]

/-! ## 6. Loop Invariant Proofs (Seed, Inner Sweep, Outer Row Sweep) -/

/-- Seed loop (`loop0`, `0x97 → 0x97`, `3 * (m - k)` fragments): fills `dp[k .. m-1]` with
`k+1 .. m` (`D (a.x.take (j+1)) [] = j + 1`). -/
private theorem seed_loop_run {a : Call} (hv : valid frameContract a = true) :
    ∀ (rem k : Nat) (s : NobleNative.Cpu),
      a.m - k = rem → k ≤ a.m →
      s.pc = 0x97 → FrameInv a s →
      RoPreserved a (frameContract.space a.m) s.heap →
      s.r .r8 = w k →
      s.r .r14 = a.base →
      s.stack 80 = some a.xptr →
      s.stack 104 = some a.yptr →
      RowInv a s.heap 0 k →
      ∃ t, Path layout (toCall (frameContract.space a.m) a) (3 * rem) s t ∧
        t.pc = 0x97 ∧ FrameInv a t ∧
        RoPreserved a (frameContract.space a.m) t.heap ∧
        t.r .r8 = w a.m ∧
        t.r .r14 = a.base ∧
        t.stack 80 = some a.xptr ∧
        t.stack 104 = some a.yptr ∧
        RowInv a t.heap 0 a.m
  | 0, k, s, hrem, hk, hpc, hf, hro, hr8, hr14, hxptr, hyptr, hrow => by
    have hkm : k = a.m := by omega
    subst hkm
    exact ⟨s, .nil s, hpc, hf, hro, hr8, hr14, hxptr, hyptr, hrow⟩
  | rem + 1, k, s, hrem, hk, hpc, hf, hro, hr8, hr14, hxptr, hyptr, hrow => by
    obtain ⟨hx, hy, hmn, hnb⟩ := valid_extent hv
    have hm_reg : a.regs .rdx = w a.m := by
      have h := hv; simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
      exact BitVec.eq_of_toNat_eq (by rw [h.1.1.1.1.1.1.1.1.1.1.1.1.1, w_toNat _ (by omega)])
    have h4k_sp : 4 * k + 4 ≤ frameContract.space a.m := by
      change 4 * k + 4 ≤ 2048 + 40 * a.m; omega
    have hloc := locate_scr hv (i := 4 * k) (n := 4) (by decide) h4k_sp
    have hshl : evalShiftOp .shl (w k) 2 = w (4 * k) := shl2_w (by omega)
    let rc := toCall (frameContract.space a.m) a
    let c : Ctx := ⟨s, [], [16 + 4 * k]⟩
    have henv : Env layout rc c [64] [] seedStores := by
      refine ⟨fun _ => hf.2.2.1, hf.2.2.2.1, ?_, ?_, ?_⟩
      · intro j hj; simp at hj; subst hj; rw [hf.2.2.2.2.2.2.2.2.2.2.1]; rfl
      · intro _ _ _ h; cases h
      · intro i e n hget t v _
        have hi : i = 0 ∧ e = .alu .add (.reg .r14) (.shift .shl (.reg .r8) 2) ∧ n = 4 := by
          cases i with
          | zero =>
            simp only [seedStores, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
            exact ⟨rfl, hget.1.symm, hget.2.symm⟩
          | succ _ => simp [seedStores] at hget
        rcases hi with ⟨rfl, rfl, rfl⟩
        have heval : E.eval c (.alu .add (.reg .r14) (.shift .shl (.reg .r8) 2)) = a.base + w (4 * k) := by
          simp only [E.eval, c, evalAluOp, hr14, hr8, hshl]
        rw [heval]
        simp only [NobleNative.storeAt, rc, toCall, hloc, c, List.getD_cons_zero]
    have hO : ∀ o ∈ stSeedStep.obls, o.Holds c := by
      rw [stSeedStep_obls]
      intro o ho; simp at ho; subst ho
      simp only [Obl.Holds, F.eval, E.eval, c, hr8, hf.2.2.2.2.2.2.2.2.2.2.1, Option.getD_some,
        hm_reg, evalCond_uge_w (by omega : k < 2^64) (by omega : a.m < 2^64)]
      simp [show ¬ (a.m ≤ k) by omega]
    have hstart : c.s.pc = 0x97 := hpc
    obtain ⟨s1, hp1, rel1⟩ := run_sound henv program_eq_scalarCodes hf.1 hf.2.1
      (by rw [hstart]; exact sym_seed_step_ok.1) hO
    have hstk := sym_seed_step_ok.2.2.2.2.2
    have hnone : ∀ q, lookup q stSeedStep.stack = none := fun q => by rw [hstk]; rfl
    have hf1 : FrameInv a s1 := rel_preserves_frame hf rel1
      (hnone 8) (hnone 16) (hnone 24) (hnone 32) (hnone 40) (hnone 48) (hnone 64) (hnone 96)
    have hheap1 : s1.heap = writeBytes (16 + 4 * k) (w (k + 1)) 4 s.heap := by
      rw [rel1.heap, sym_seed_step_ok.2.2.2.2.1]
      simp only [applyWrites, c, List.getD_cons_zero, E.eval, evalAluOp, hr8,
        show (1#64 : W) = w 1 from rfl, add_w_eq]
    have hro1 : RoPreserved a (frameContract.space a.m) s1.heap := by
      rw [hheap1]; exact hro.write_scr h4k_sp
    have hrow1 : RowInv a s1.heap 0 (k + 1) := by
      intro j hj
      rw [hheap1]
      by_cases hjk : j = k
      · subst hjk
        have hD : D (a.x.take (j + 1)) (a.y.take 0) = j + 1 := by
          simp only [List.take_zero, D_nil, List.length_take, hx]
          omega
        rw [hD]
        exact loadBytes4_writeBytes4 (16 + 4 * j) (w (j + 1)) s.heap
          (by rw [hro.1]; simp [regions, NobleNative.total]; omega)
          (by rw [w_toNat _ (by omega)]; omega)
      · rw [loadBytes4_writeBytes4_other (16 + 4 * k) (16 + 4 * j) _ _ (by omega)]
        exact hrow j (by omega)
    have hr8' : s1.r .r8 = w (k + 1) := by
      rw [rel1.regs .r8]; dsimp only [NobleNative.Sym.Regs.get]; rw [sym_seed_step_ok.2.2.1]
      simp only [E.eval, evalAluOp, c, hr8, show (1#64 : W) = w 1 from rfl, add_w_eq]
    have hr14' : s1.r .r14 = a.base := by
      rw [rel1.regs .r14]; dsimp only [NobleNative.Sym.Regs.get]; rw [sym_seed_step_ok.2.2.2.1]; exact hr14
    have hxptr' : s1.stack 80 = some a.xptr := by
      rw [rel1.keep 80 (by decide) (by decide) (hnone 80)]; exact hxptr
    have hyptr' : s1.stack 104 = some a.yptr := by
      rw [rel1.keep 104 (by decide) (by decide) (hnone 104)]; exact hyptr
    obtain ⟨t, hp2, ht⟩ := seed_loop_run hv rem (k + 1) s1 (by omega) (by omega)
      (by rw [rel1.pc, sym_seed_step_ok.2.1]) hf1 hro1 hr8' hr14' hxptr' hyptr' hrow1
    exact ⟨t, by have := Path.cat hp1 hp2; rwa [show 3 + 3 * rem = 3 * (rem + 1) by omega] at this, ht⟩

/-- Helper lemma: exact inner-loop step (`0xfd → 0xfd`, `≤ 8` fragments) updating column `j0`
from `D (a.x.take (j0+1)) (a.y.take i0)` to `D (a.x.take (j0+1)) (a.y.take (i0+1))`. -/
private theorem inner_step_run {a : Call} (hv : valid frameContract a = true)
    {i0 j0 : Nat} (hi : i0 < a.n) (hj : j0 < a.m) {yb : UInt8} (hyb : a.y[i0]? = some yb)
    {s : NobleNative.Cpu} (hpc : s.pc = 0xfd) (hf : FrameInv a s)
    (hro : RoPreserved a (frameContract.space a.m) s.heap)
    (hr9 : s.r .r9 = w j0) (hr14 : s.r .r14 = a.base)
    (hr15 : s.r .r15 = w (D (a.x.take j0) (a.y.take i0)))
    (hr13 : s.r .r13 = w (D (a.x.take j0) (a.y.take (i0 + 1))))
    (h72 : s.stack 72 = some (w yb.toNat))
    (h80 : s.stack 80 = some a.xptr) (h88 : s.stack 88 = some (w i0))
    (h104 : s.stack 104 = some a.yptr)
    (hrow : InnerRowInv a s.heap i0 j0) :
    ∃ t, Path layout (toCall (frameContract.space a.m) a) 8 s t ∧
      t.pc = 0xfd ∧ FrameInv a t ∧
      RoPreserved a (frameContract.space a.m) t.heap ∧
      t.r .r9 = w (j0 + 1) ∧ t.r .r14 = a.base ∧
      t.r .r15 = w (D (a.x.take (j0 + 1)) (a.y.take i0)) ∧
      t.r .r13 = w (D (a.x.take (j0 + 1)) (a.y.take (i0 + 1))) ∧
      t.stack 72 = some (w yb.toNat) ∧
      t.stack 80 = some a.xptr ∧ t.stack 88 = some (w i0) ∧
      t.stack 104 = some a.yptr ∧
      InnerRowInv a t.heap i0 (j0 + 1) := by
  obtain ⟨hx, hy, hmn, hnb⟩ := valid_extent hv
  have hm_reg : a.regs .rdx = w a.m := by
    have h := hv; simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
    exact BitVec.eq_of_toNat_eq (by rw [h.1.1.1.1.1.1.1.1.1.1.1.1.1, w_toNat _ (by omega)])
  have hx_lt : j0 < a.x.length := by omega
  let xb : UInt8 := a.x[j0]'hx_lt
  have hxb_get : a.x[j0]? = some xb := List.getElem?_eq_getElem hx_lt
  have hx_get := x_get hxb_get
  have hxm := valid_xmem hv
  have hx_addr : a.xptr + w j0 = a.io + w (a.xo + j0) := by rw [Call.xptr, add_w_add]
  have hx_in : a.xo + j0 < a.input.size := by have := hx_get.1; omega
  have hx_inp : a.input[a.xo + j0]? = some xb := hx_get.2
  have h4j_sp : 4 * j0 + 4 ≤ frameContract.space a.m := by
    change 4 * j0 + 4 ≤ 2048 + 40 * a.m; omega
  have hloc_scr := locate_scr hv (i := 4 * j0) (n := 4) (by decide) h4j_sp
  have hloc_inp := locate_inp hv hx_in
  let oldN := D (a.x.take (j0 + 1)) (a.y.take i0)
  let diagN := D (a.x.take j0) (a.y.take i0)
  let leftN := D (a.x.take j0) (a.y.take (i0 + 1))
  have hold_le : oldN ≤ a.n := D_take_lt a hv (j0 + 1) i0
  have hdiag_le : diagN ≤ a.n := D_take_lt a hv j0 i0
  have hleft_le : leftN ≤ a.n := D_take_lt a hv j0 (i0 + 1)
  let delN := oldN + 1
  let insN := leftN + 1
  let repN := diagN + cost xb yb
  let bestN := min (min delN insN) repN
  have hbest_eq : bestN = D (a.x.take (j0 + 1)) (a.y.take (i0 + 1)) := by
    have hxt : a.x.take (j0 + 1) = a.x.take j0 ++ [xb] :=
      List.take_succ_eq_append_getElem hx_lt
    have hyt : a.y.take (i0 + 1) = a.y.take i0 ++ [yb] := by
      have hy_lt : i0 < a.y.length := by omega
      have hy_el : a.y[i0]'hy_lt = yb := by
        rw [List.getElem?_eq_getElem hy_lt] at hyb; exact Option.some.inj hyb
      rw [← hy_el]; exact List.take_succ_eq_append_getElem hy_lt
    have hstep := D_step (a.x.take j0) (a.y.take i0) xb yb
    rw [← hxt, ← hyt] at hstep
    exact hstep.symm
  have hcost_le : cost xb yb ≤ 1 := by unfold cost; split <;> omega
  have hshl : evalShiftOp .shl (w j0) 2 = w (4 * j0) := shl2_w (by omega)
  let rc := toCall (frameContract.space a.m) a
  let c : Ctx := ⟨s, [w oldN, w xb.toNat], [16 + 4 * j0]⟩
  have hload_old : NobleNative.loadAt rc s (a.base + w (4 * j0)) 4 = some (w oldN) := by
    simp only [NobleNative.loadAt, rc, toCall, hloc_scr]
    exact hrow.2 j0 (Nat.le_refl _) hj
  have hload_xb : NobleNative.loadAt rc s (a.xptr + w j0) 1 = some (w xb.toNat) := by
    simp only [NobleNative.loadAt, rc, toCall, hx_addr, hloc_inp]
    have hget : s.heap[16 + frameContract.space a.m + (a.xo + j0)]? = some (some xb) := by
      rw [hro.2.2 _ hx_in, heap0_inp _ a hx_in]
      have : a.input[a.xo + j0]'hx_in = xb := by
        rw [Array.getElem?_eq_getElem hx_in] at hx_inp; exact Option.some.inj hx_inp
      rw [this]
    exact loadBytes1_eq s.heap _ xb hget
  have henv : Env layout rc c [64, 72, 80] innerLoads innerStores := by
    refine ⟨fun _ => hf.2.2.1, hf.2.2.2.1, ?_, ?_, ?_⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · rw [hf.2.2.2.2.2.2.2.2.2.2.1]; rfl
      · rw [h72]; rfl
      · rw [h80]; rfl
    · intro i e n hget
      match i with
      | 0 =>
        simp only [innerLoads, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
        rcases hget with ⟨rfl, rfl⟩
        have hev : E.eval c (.alu .add (.reg .r14) (.shift .shl (.reg .r9) 2)) = a.base + w (4 * j0) := by
          simp only [E.eval, c, evalAluOp, hr14, hr9, hshl]
        rw [hev]; exact hload_old
      | 1 =>
        simp only [innerLoads, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hget
        rcases hget with ⟨rfl, rfl⟩
        have hev : E.eval c (.alu .add (.slot 80) (.reg .r9)) = a.xptr + w j0 := by
          simp only [E.eval, c, evalAluOp, h80, Option.getD_some, hr9]
        rw [hev]; exact hload_xb
      | _ + 2 => simp [innerLoads] at hget
    · intro i e n hget t v _
      match i with
      | 0 =>
        simp only [innerStores, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
        rcases hget with ⟨rfl, rfl⟩
        have hev : E.eval c (.alu .add (.reg .r14) (.shift .shl (.reg .r9) 2)) = a.base + w (4 * j0) := by
          simp only [E.eval, c, evalAluOp, hr14, hr9, hshl]
        rw [hev]
        simp only [NobleNative.storeAt, rc, toCall, hloc_scr, c, List.getD_cons_zero]
      | _ + 1 => simp [innerStores] at hget
  have hcost_ev : innerCostE.eval c = w (cost xb yb) := by
    simp only [innerCostE, E.eval, evalAluOp, c, List.getD_cons_succ, List.getD_cons_zero,
      h72, Option.getD_some]
    exact cost_word_eval (s.r .rax) xb yb
  have hdel_ev : innerDelE.eval c = w delN := by
    simp only [innerDelE, E.eval, evalAluOp, c, List.getD_cons_zero,
      show (1#64 : W) = w 1 from rfl, add_w_eq, delN]
  have hins_ev : innerInsE.eval c = w insN := by
    simp only [innerInsE, E.eval, evalAluOp, c, hr13,
      show (1#64 : W) = w 1 from rfl, add_w_eq, insN, leftN]
  have hrep_ev : innerRepE.eval c = w repN := by
    simp only [innerRepE, E.eval, evalAluOp, c, hr15, hcost_ev, add_w_eq, repN, diagN]
  have finish_from_rel : ∀ {k : Nat} {S : St} {t : NobleNative.Cpu},
      k ≤ 8 → Path layout rc k s t → Rel layout rc c S t →
      S.pc = 0xfd →
      S.regs.r9 = .alu .add (.reg .r9) (.lit 1#64) →
      S.regs.r14 = .reg .r14 →
      S.regs.r15 = .val 0 →
      (S.regs.r13).eval c = w bestN →
      S.writes = [(0, S.regs.r13, 4)] →
      lookup 8 S.stack = none → lookup 16 S.stack = none →
      lookup 24 S.stack = none → lookup 32 S.stack = none →
      lookup 40 S.stack = none → lookup 48 S.stack = none →
      lookup 64 S.stack = none → lookup 72 S.stack = none →
      lookup 80 S.stack = none → lookup 88 S.stack = none →
      lookup 96 S.stack = none → lookup 104 S.stack = none →
      ∃ t', Path layout rc 8 s t' ∧
        t'.pc = 0xfd ∧ FrameInv a t' ∧
        RoPreserved a (frameContract.space a.m) t'.heap ∧
        t'.r .r9 = w (j0 + 1) ∧ t'.r .r14 = a.base ∧
        t'.r .r15 = w oldN ∧ t'.r .r13 = w (D (a.x.take (j0 + 1)) (a.y.take (i0 + 1))) ∧
        t'.stack 72 = some (w yb.toNat) ∧
        t'.stack 80 = some a.xptr ∧ t'.stack 88 = some (w i0) ∧
        t'.stack 104 = some a.yptr ∧
        InnerRowInv a t'.heap i0 (j0 + 1) := by
    intro k S t hk hp rel hpcS hr9S hr14S hr15S hr13E hwS
      hn8 hn16 hn24 hn32 hn40 hn48 hn64 hn72 hn80 hn88 hn96 hn104
    have hft := rel_preserves_frame hf rel hn8 hn16 hn24 hn32 hn40 hn48 hn64 hn96
    have hheap' : t.heap = writeBytes (16 + 4 * j0) (w bestN) 4 s.heap := by
      rw [rel.heap, hwS]
      simp only [applyWrites, c, List.getD_cons_zero, hr13E]
    have hro' : RoPreserved a (frameContract.space a.m) t.heap := by
      rw [hheap']; exact hro.write_scr h4j_sp
    have hrow' : InnerRowInv a t.heap i0 (j0 + 1) := by
      constructor
      · intro j hj'
        rw [hheap']
        by_cases hjeq : j = j0
        · subst hjeq
          rw [← hbest_eq]
          exact loadBytes4_writeBytes4 (16 + 4 * j) (w bestN) s.heap
            (by rw [hro.1]; simp [regions, NobleNative.total]; omega)
            (by rw [w_toNat _ (by omega)]; omega)
        · rw [loadBytes4_writeBytes4_other (16 + 4 * j0) (16 + 4 * j) _ _ (by omega)]
          exact hrow.1 j (by omega)
      · intro j hj1 hj2
        rw [hheap', loadBytes4_writeBytes4_other (16 + 4 * j0) (16 + 4 * j) _ _ (by omega)]
        exact hrow.2 j (by omega) hj2
    refine ⟨t, Path.mono hp hk, by rw [rel.pc, hpcS], hft, hro', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrow'⟩
    · rw [rel.regs .r9]; dsimp only [NobleNative.Sym.Regs.get]; rw [hr9S]
      simp only [E.eval, evalAluOp, c, hr9, show (1#64 : W) = w 1 from rfl, add_w_eq]
    · rw [rel.regs .r14]; dsimp only [NobleNative.Sym.Regs.get]; rw [hr14S]; exact hr14
    · rw [rel.regs .r15]; dsimp only [NobleNative.Sym.Regs.get]; rw [hr15S]; rfl
    · rw [rel.regs .r13]; dsimp only [NobleNative.Sym.Regs.get]; rw [hr13E, hbest_eq]
    · rw [rel.keep 72 (by decide) (by decide) hn72]; exact h72
    · rw [rel.keep 80 (by decide) (by decide) hn80]; exact h80
    · rw [rel.keep 88 (by decide) (by decide) hn88]; exact h88
    · rw [rel.keep 104 (by decide) (by decide) hn104]; exact h104
  by_cases h1 : insN < delN
  · by_cases h2 : repN < insN
    · have hbest : bestN = repN := by unfold bestN; omega
      have hobls := stInnerFF_obls.1
      have hr13w := stInnerFF_obls.2
      have hO : ∀ o ∈ stInnerFF.obls, o.Holds c := by
        rw [hobls]; intro o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · simp only [Obl.Holds, F.eval, E.eval, c, hr9, hf.2.2.2.2.2.2.2.2.2.2.1,
            Option.getD_some, hm_reg, evalCond_uge_w (by omega : j0 < 2^64) (by omega : a.m < 2^64)]
          simp [show ¬ (a.m ≤ j0) by omega]
        · simp only [Obl.Holds, F.eval, hins_ev, hdel_ev,
            evalCond_uge_w (by omega : insN < 2^64) (by omega : delN < 2^64)]
          simp [show ¬ (delN ≤ insN) by omega]
        · simp only [Obl.Holds, F.eval, hrep_ev, hins_ev,
            evalCond_uge_w (by omega : repN < 2^64) (by omega : insN < 2^64)]
          simp [show ¬ (insN ≤ repN) by omega]
      obtain ⟨t, hp, rel⟩ := run_sound henv program_eq_scalarCodes hf.1 hf.2.1
        (by rw [show c.s.pc = 0xfd from hpc]; exact sym_inner_FF_ok.1) hO
      have hok := sym_inner_FF_ok
      exact finish_from_rel (Nat.le_refl 8) hp rel hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1
        (by rw [hr13w.1, hrep_ev, hbest]) (by rw [hr13w.1, hr13w.2])
        hok.2.2.2.2.2.1 hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · have hbest : bestN = insN := by unfold bestN; omega
      have hobls := stInnerFT_obls.1
      have hr13w := stInnerFT_obls.2
      have hO : ∀ o ∈ stInnerFT.obls, o.Holds c := by
        rw [hobls]; intro o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · simp only [Obl.Holds, F.eval, E.eval, c, hr9, hf.2.2.2.2.2.2.2.2.2.2.1,
            Option.getD_some, hm_reg, evalCond_uge_w (by omega : j0 < 2^64) (by omega : a.m < 2^64)]
          simp [show ¬ (a.m ≤ j0) by omega]
        · simp only [Obl.Holds, F.eval, hins_ev, hdel_ev,
            evalCond_uge_w (by omega : insN < 2^64) (by omega : delN < 2^64)]
          simp [show ¬ (delN ≤ insN) by omega]
        · simp only [Obl.Holds, F.eval, hrep_ev, hins_ev,
            evalCond_uge_w (by omega : repN < 2^64) (by omega : insN < 2^64)]
          simp [show insN ≤ repN by omega]
      obtain ⟨t, hp, rel⟩ := run_sound henv program_eq_scalarCodes hf.1 hf.2.1
        (by rw [show c.s.pc = 0xfd from hpc]; exact sym_inner_FT_ok.1) hO
      have hok := sym_inner_FT_ok
      exact finish_from_rel (by decide) hp rel hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1
        (by rw [hr13w.1, hins_ev, hbest]) (by rw [hr13w.1, hr13w.2])
        hok.2.2.2.2.2.1 hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · by_cases h2 : repN < delN
    · have hbest : bestN = repN := by unfold bestN; omega
      have hobls := stInnerTF_obls.1
      have hr13w := stInnerTF_obls.2
      have hO : ∀ o ∈ stInnerTF.obls, o.Holds c := by
        rw [hobls]; intro o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · simp only [Obl.Holds, F.eval, E.eval, c, hr9, hf.2.2.2.2.2.2.2.2.2.2.1,
            Option.getD_some, hm_reg, evalCond_uge_w (by omega : j0 < 2^64) (by omega : a.m < 2^64)]
          simp [show ¬ (a.m ≤ j0) by omega]
        · simp only [Obl.Holds, F.eval, hins_ev, hdel_ev,
            evalCond_uge_w (by omega : insN < 2^64) (by omega : delN < 2^64)]
          simp [show delN ≤ insN by omega]
        · simp only [Obl.Holds, F.eval, hrep_ev, hdel_ev,
            evalCond_uge_w (by omega : repN < 2^64) (by omega : delN < 2^64)]
          simp [show ¬ (delN ≤ repN) by omega]
      obtain ⟨t, hp, rel⟩ := run_sound henv program_eq_scalarCodes hf.1 hf.2.1
        (by rw [show c.s.pc = 0xfd from hpc]; exact sym_inner_TF_ok.1) hO
      have hok := sym_inner_TF_ok
      exact finish_from_rel (by decide) hp rel hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1
        (by rw [hr13w.1, hrep_ev, hbest]) (by rw [hr13w.1, hr13w.2])
        hok.2.2.2.2.2.1 hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · have hbest : bestN = delN := by unfold bestN; omega
      have hobls := stInnerTT_obls.1
      have hr13w := stInnerTT_obls.2
      have hO : ∀ o ∈ stInnerTT.obls, o.Holds c := by
        rw [hobls]; intro o ho
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · simp only [Obl.Holds, F.eval, E.eval, c, hr9, hf.2.2.2.2.2.2.2.2.2.2.1,
            Option.getD_some, hm_reg, evalCond_uge_w (by omega : j0 < 2^64) (by omega : a.m < 2^64)]
          simp [show ¬ (a.m ≤ j0) by omega]
        · simp only [Obl.Holds, F.eval, hins_ev, hdel_ev,
            evalCond_uge_w (by omega : insN < 2^64) (by omega : delN < 2^64)]
          simp [show delN ≤ insN by omega]
        · simp only [Obl.Holds, F.eval, hrep_ev, hdel_ev,
            evalCond_uge_w (by omega : repN < 2^64) (by omega : delN < 2^64)]
          simp [show delN ≤ repN by omega]
      obtain ⟨t, hp, rel⟩ := run_sound henv program_eq_scalarCodes hf.1 hf.2.1
        (by rw [show c.s.pc = 0xfd from hpc]; exact sym_inner_TT_ok.1) hO
      have hok := sym_inner_TT_ok
      exact finish_from_rel (by decide) hp rel hok.2.1 hok.2.2.1 hok.2.2.2.1 hok.2.2.2.2.1
        (by rw [hr13w.1, hdel_ev, hbest]) (by rw [hr13w.1, hr13w.2])
        hok.2.2.2.2.2.1 hok.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Full inner loop (`loop2`, `8 * (m - j0)` fragments) sweeping columns `j0 .. m-1`. -/
private theorem inner_loop_run {a : Call} (hv : valid frameContract a = true)
    {i0 : Nat} (hi : i0 < a.n) {yb : UInt8} (hyb : a.y[i0]? = some yb) :
    ∀ (rem j0 : Nat) (s : NobleNative.Cpu),
      a.m - j0 = rem → j0 ≤ a.m →
      s.pc = 0xfd → FrameInv a s →
      RoPreserved a (frameContract.space a.m) s.heap →
      s.r .r9 = w j0 → s.r .r14 = a.base →
      s.r .r15 = w (D (a.x.take j0) (a.y.take i0)) →
      s.r .r13 = w (D (a.x.take j0) (a.y.take (i0 + 1))) →
      s.stack 72 = some (w yb.toNat) →
      s.stack 80 = some a.xptr → s.stack 88 = some (w i0) →
      s.stack 104 = some a.yptr →
      InnerRowInv a s.heap i0 j0 →
      ∃ t, Path layout (toCall (frameContract.space a.m) a) (8 * rem) s t ∧
        t.pc = 0xfd ∧ FrameInv a t ∧
        RoPreserved a (frameContract.space a.m) t.heap ∧
        t.r .r9 = w a.m ∧ t.r .r14 = a.base ∧
        t.r .r13 = w (D a.x (a.y.take (i0 + 1))) ∧
        t.stack 80 = some a.xptr ∧ t.stack 88 = some (w i0) ∧
        t.stack 104 = some a.yptr ∧
        RowInv a t.heap (i0 + 1) a.m
  | 0, j0, s, hrem, hj, hpc, hf, hro, hr9, hr14, _, hr13, _, h80, h88, h104, hrow => by
    obtain ⟨hx, _, _, _⟩ := valid_extent hv
    have hjm : j0 = a.m := by omega
    subst hjm
    have hxt : a.x.take a.m = a.x := by rw [← hx, List.take_length]
    rw [hxt] at hr13
    exact ⟨s, .nil s, hpc, hf, hro, hr9, hr14, hr13, h80, h88, h104, hrow.1⟩
  | rem + 1, j0, s, hrem, hj, hpc, hf, hro, hr9, hr14, hr15, hr13, h72, h80, h88, h104, hrow => by
    obtain ⟨s1, hp1, hpc1, hf1, hro1, hr9', hr14', hr15', hr13', h72', h80', h88', h104', hrow1⟩ :=
      inner_step_run hv hi (by omega) hyb hpc hf hro hr9 hr14 hr15 hr13 h72 h80 h88 h104 hrow
    obtain ⟨t, hp2, ht⟩ := inner_loop_run hv hi hyb rem (j0 + 1) s1 (by omega) (by omega)
      hpc1 hf1 hro1 hr9' hr14' hr15' hr13' h72' h80' h88' h104' hrow1
    exact ⟨t, by have := Path.cat hp1 hp2; rwa [show 8 + 8 * rem = 8 * (rem + 1) by omega] at this, ht⟩

/-- Outer row loop (`loop1`, `(8 * m + 4) * (n - i0)` fragments) sweeping rows `i0 .. n-1`. -/
private theorem outer_loop_run {a : Call} (hv : valid frameContract a = true) :
    ∀ (rem i0 : Nat) (s : NobleNative.Cpu),
      a.n - i0 = rem → i0 ≤ a.n →
      s.pc = 0xca → FrameInv a s →
      RoPreserved a (frameContract.space a.m) s.heap →
      s.r .r14 = a.base →
      (1 ≤ i0 → s.r .r13 = w (D a.x (a.y.take i0))) →
      s.stack 80 = some a.xptr → s.stack 88 = some (w i0) →
      s.stack 104 = some a.yptr →
      RowInv a s.heap i0 a.m →
      ∃ t, Path layout (toCall (frameContract.space a.m) a) (rem * (8 * a.m + 4)) s t ∧
        t.pc = 0xca ∧ FrameInv a t ∧
        RoPreserved a (frameContract.space a.m) t.heap ∧
        (1 ≤ a.n → t.r .r13 = w (D a.x a.y)) ∧
        t.stack 88 = some (w a.n)
  | 0, i0, s, hrem, hi, hpc, hf, hro, _, hr13, _, h88, _, _ => by
    obtain ⟨_, hy, _, _⟩ := valid_extent hv
    have hin : i0 = a.n := by omega
    subst hin
    have hyt : a.y.take a.n = a.y := by rw [← hy, List.take_length]
    rw [hyt] at hr13
    exact ⟨s, by simpa using Path.nil (L := layout) (a := toCall (frameContract.space a.m) a) s,
      hpc, hf, hro, hr13, h88⟩
  | rem + 1, i0, s, hrem, hi, hpc, hf, hro, hr14, _, h80, h88, h104, hrow => by
    obtain ⟨hx, hy, hmn, hnb⟩ := valid_extent hv
    have hm_reg : a.regs .rdx = w a.m := by
      have h := hv; simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
      exact BitVec.eq_of_toNat_eq (by rw [h.1.1.1.1.1.1.1.1.1.1.1.1.1, w_toNat _ (by omega)])
    have hn_reg : a.regs .rcx = w a.n := by
      have h := hv; simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
      exact BitVec.eq_of_toNat_eq (by rw [h.1.1.1.1.1.1.1.1.1.1.1.1.2, w_toNat _ (by omega)])
    have hy_lt : i0 < a.y.length := by omega
    let yb : UInt8 := a.y[i0]'hy_lt
    have hyb_get : a.y[i0]? = some yb := List.getElem?_eq_getElem hy_lt
    have hy_get := y_get hyb_get
    have hym := valid_ymem hv
    have hy_addr : a.yptr + w i0 = a.io + w (a.yo + i0) := by rw [Call.yptr, add_w_add]
    have hy_in : a.yo + i0 < a.input.size := by have := hy_get.1; omega
    have hy_inp : a.input[a.yo + i0]? = some yb := hy_get.2
    have hloc_inp := locate_inp hv hy_in
    let rc := toCall (frameContract.space a.m) a
    let c1 : Ctx := ⟨s, [w yb.toNat], []⟩
    have hload_yb : NobleNative.loadAt rc s (a.yptr + w i0) 1 = some (w yb.toNat) := by
      simp only [NobleNative.loadAt, rc, toCall, hy_addr, hloc_inp]
      have hget : s.heap[16 + frameContract.space a.m + (a.yo + i0)]? = some (some yb) := by
        rw [hro.2.2 _ hy_in, heap0_inp _ a hy_in]
        have : a.input[a.yo + i0]'hy_in = yb := by
          rw [Array.getElem?_eq_getElem hy_in] at hy_inp; exact Option.some.inj hy_inp
        rw [this]
      exact loadBytes1_eq s.heap _ yb hget
    have henv1 : Env layout rc c1 [88, 96, 104] outerEnterLoads [] := by
      refine ⟨fun _ => hf.2.2.1, hf.2.2.2.1, ?_, ?_, ?_⟩
      · intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · rw [h88]; rfl
        · rw [hf.2.2.2.2.2.2.2.2.2.2.2]; rfl
        · rw [h104]; rfl
      · intro i e n hget
        match i with
        | 0 =>
          simp only [outerEnterLoads, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
          rcases hget with ⟨rfl, rfl⟩
          have hev : E.eval c1 (.alu .add (.slot 104) (.slot 88)) = a.yptr + w i0 := by
            simp only [E.eval, c1, evalAluOp, h104, h88, Option.getD_some]
          rw [hev]; exact hload_yb
        | _ + 1 => simp [outerEnterLoads] at hget
      · intro _ _ _ h; cases h
    have hO1 : ∀ o ∈ stOuterEnter.obls, o.Holds c1 := by
      rw [stOuterEnter_obls]; intro o ho; simp at ho; subst ho
      simp only [Obl.Holds, F.eval, E.eval, c1, h88, hf.2.2.2.2.2.2.2.2.2.2.2, Option.getD_some,
        hn_reg, evalCond_uge_w (by omega : i0 < 2^64) (by omega : a.n < 2^64)]
      simp [show ¬ (a.n ≤ i0) by omega]
    obtain ⟨s1, hp1, rel1⟩ := run_sound henv1 program_eq_scalarCodes hf.1 hf.2.1
      (by rw [show c1.s.pc = 0xca from hpc]; exact sym_outer_enter_ok.1) hO1
    obtain ⟨_, hpc1, hr9_1, hr14_1, hr15_1, hr13_1, hw1, h72_1,
      hn8, hn16, hn24, hn32, hn40, hn48, hn64, hn80, hn88, hn96, hn104⟩ := sym_outer_enter_ok
    have hf1 := rel_preserves_frame hf rel1 hn8 hn16 hn24 hn32 hn40 hn48 hn64 hn96
    have hheap1 : s1.heap = s.heap := by rw [rel1.heap, hw1]; rfl
    have hD0 : D (a.x.take 0) (a.y.take i0) = i0 := by
      simp only [List.take_zero, nil_D, List.length_take, hy]; omega
    have hD1 : D (a.x.take 0) (a.y.take (i0 + 1)) = i0 + 1 := by
      simp only [List.take_zero, nil_D, List.length_take, hy]; omega
    have h72' : s1.stack 72 = some (w yb.toNat) := rel1.slots 72 _ h72_1
    have h80' : s1.stack 80 = some a.xptr := by rw [rel1.keep 80 (by decide) (by decide) hn80]; exact h80
    have h88' : s1.stack 88 = some (w i0) := by rw [rel1.keep 88 (by decide) (by decide) hn88]; exact h88
    have h104' : s1.stack 104 = some a.yptr := by rw [rel1.keep 104 (by decide) (by decide) hn104]; exact h104
    obtain ⟨s2, hp2, hpc2, hf2, hro2, hr9_2, hr14_2, hr13_2, h80_2, h88_2, h104_2, hrow2⟩ :=
      inner_loop_run hv (by omega) hyb_get a.m 0 s1 (by omega) (Nat.zero_le _)
        (by rw [rel1.pc, hpc1]) hf1 (by rw [hheap1]; exact hro)
        (by rw [rel1.regs .r9]; dsimp only [NobleNative.Sym.Regs.get]; rw [hr9_1]; rfl)
        (by rw [rel1.regs .r14]; dsimp only [NobleNative.Sym.Regs.get]; rw [hr14_1]; exact hr14)
        (by rw [rel1.regs .r15]; dsimp only [NobleNative.Sym.Regs.get]; rw [hr15_1]
            simp only [E.eval, c1, h88, Option.getD_some, hD0])
        (by rw [rel1.regs .r13]; dsimp only [NobleNative.Sym.Regs.get]; rw [hr13_1]
            simp only [E.eval, evalAluOp, c1, h88, Option.getD_some,
              show (1#64 : W) = w 1 from rfl, add_w_eq, hD1])
        h72' h80' h88' h104'
        ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun j _ hjm => by rw [hheap1]; exact hrow j hjm⟩
    let c3 : Ctx := ⟨s2, [], []⟩
    have henv3 : Env layout rc c3 [64, 88] [] [] := by
      refine ⟨fun _ => hf2.2.2.1, hf2.2.2.2.1, ?_, (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [hf2.s64]; rfl
      · rw [h88_2]; rfl
    have hO3 : ∀ o ∈ stOuterLatch.obls, o.Holds c3 := by
      rw [stOuterLatch_obls]; intro o ho; simp at ho; subst ho
      simp only [Obl.Holds, F.eval, E.eval, c3, hr9_2, hf2.s64, Option.getD_some,
        hm_reg, evalCond_uge_w (by omega : a.m < 2^64) (by omega : a.m < 2^64)]
      simp
    obtain ⟨s3, hp3, rel3⟩ := run_sound henv3 program_eq_scalarCodes hf2.1 hf2.2.1
      (by rw [show c3.s.pc = 0xfd from hpc2]; exact sym_outer_latch_ok.1) hO3
    have hok3 := sym_outer_latch_ok
    have hf3 := rel_preserves_frame hf2 rel3
      hok3.2.2.2.2.2.2.1 hok3.2.2.2.2.2.2.2.1 hok3.2.2.2.2.2.2.2.2.1
      hok3.2.2.2.2.2.2.2.2.2.1 hok3.2.2.2.2.2.2.2.2.2.2.1 hok3.2.2.2.2.2.2.2.2.2.2.2.1
      hok3.2.2.2.2.2.2.2.2.2.2.2.2.1 hok3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hheap3 : s3.heap = s2.heap := by rw [rel3.heap, hok3.2.2.2.2.1]; rfl
    have h88_3 : s3.stack 88 = some (w (i0 + 1)) := by
      rw [rel3.slots 88 _ hok3.2.2.2.2.2.1]
      simp only [E.eval, evalAluOp, c3, h88_2, Option.getD_some,
        show (1#64 : W) = w 1 from rfl, add_w_eq]
    have h80_3 : s3.stack 80 = some a.xptr := by
      rw [rel3.keep 80 (by decide) (by decide) hok3.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact h80_2
    have h104_3 : s3.stack 104 = some a.yptr := by
      rw [rel3.keep 104 (by decide) (by decide) hok3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; exact h104_2
    have hr14_3 : s3.r .r14 = a.base := by
      rw [rel3.regs .r14]; dsimp only [NobleNative.Sym.Regs.get]; rw [hok3.2.2.1]; exact hr14_2
    have hr13_3 : s3.r .r13 = w (D a.x (a.y.take (i0 + 1))) := by
      rw [rel3.regs .r13]; dsimp only [NobleNative.Sym.Regs.get]; rw [hok3.2.2.2.1]; exact hr13_2
    obtain ⟨t, hp4, ht⟩ := outer_loop_run hv rem (i0 + 1) s3 (by omega) (by omega)
      (by rw [rel3.pc, hok3.2.1]) hf3 (by rw [hheap3]; exact hro2) hr14_3 (fun _ => hr13_3)
      h80_3 h88_3 h104_3 (by rw [hheap3]; exact hrow2)
    have hpath : Path layout rc ((rem + 1) * (8 * a.m + 4)) s t := by
      have h123 := Path.cat (Path.cat hp1 hp2) hp3
      have hall := Path.cat h123 hp4
      have hmath : 2 + 8 * a.m + 2 + rem * (8 * a.m + 4) = (rem + 1) * (8 * a.m + 4) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rwa [hmath] at hall
    exact ⟨t, hpath, ht⟩

/-! ## 7. End-to-End Native x86-64 Refinement & Rejection Theorems -/

/-- Full native refinement theorem for the exact `415 B` regalloc-lowered x86-64 binary of
`kernels/search/levenshtein_scalar.nssa` (`noble_levenshtein_scalar`):
for every valid `byte-levenshtein/v1` call (`valid frameContract a = true`, arbitrary
`a.stackMem0 : Mem`, arbitrary `0 ≤ a.m ≤ a.n ≤ 1073741823`, arbitrary input bytes):
1. Strictly binds the `415 B` image bytes (`ImageBound layout (imageBytes layout.image) = true`).
2. Terminates deterministically within closed-form `scalarFragBound a.m a.n` fragments and
   exact `ResourceUnit::InclusiveNativeInstructions` bound `scalarInsnBound a.m a.n`
   (NO existential fuel `∃ N`!).
3. Restores `rsp` and all System V callee-saved registers and returns to `readMem64Le a.stackMem0 a.sp`.
4. Returns `(t.r .rax).toNat = NobleByteLev.scalar a.x a.y = NobleByteLev.D a.x a.y` and
   `NobleByteLev.Optimal a.x a.y (t.r .rax).toNat`.
5. Preserves every caller-visible read-only byte (16-byte header + input buffer) unchanged. -/
theorem valid_run {a : Call} (hv : valid frameContract a = true) :
    let rc := toCall (frameContract.space a.m) a
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ t insns,
      (∀ f, scalarFragBound a.m a.n ≤ f →
        execRegionInsns layout rc f (NobleNative.entry rc) = some (t, insns)) ∧
      (∀ f, scalarFragBound a.m a.n ≤ f →
        runMachine layout rc f (NobleNative.entry rc) = some t) ∧
      insns ≤ scalarInsnBound a.m a.n ∧
      restored a t = true ∧
      (t.r .rax).toNat = NobleByteLev.scalar a.x a.y ∧
      (t.r .rax).toNat = NobleByteLev.D a.x a.y ∧
      NobleByteLev.Optimal a.x a.y (t.r .rax).toNat ∧
      (∀ p o, NobleNative.locate rc.regions 0 p.toNat 1 = some (o, false) →
        callerVisibleMem rc t.heap p = callerVisibleMem rc rc.heap0 p) := by
  intro rc
  obtain ⟨hx, hy, hmn, hnb⟩ := valid_extent hv
  have hm_reg : a.regs .rdx = w a.m := by
    have h := hv; simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
    exact BitVec.eq_of_toNat_eq (by rw [h.1.1.1.1.1.1.1.1.1.1.1.1.1, w_toNat _ (by omega)])
  have hn_reg : a.regs .rcx = w a.n := by
    have h := hv; simp only [valid, Bool.and_eq_true, beq_iff_eq] at h
    exact BitVec.eq_of_toNat_eq (by rw [h.1.1.1.1.1.1.1.1.1.1.1.1.2, w_toNat _ (by omega)])
  have hv_rc : NobleNative.valid layout rc = true :=
    toCall_valid (L := frameContract) (L' := layout) rfl hv (by change 0 < 2048 + 40 * a.m; omega)
  obtain ⟨s1, hp0, hpc1, hok1, hlive1, hheap1, hrbp1, hrsp1, hr8_1, hr9_1, hrax1, hr10_1,
    hs8, hs16, hs24, hs32, hs40, hs48, hs64, hs96⟩ := step_b000 hv_rc
  have hf1 : FrameInv a s1 :=
    ⟨hok1, hlive1, hrbp1, hrsp1, hs8, hs16, hs24, hs32, hs40, hs48, hs64, hs96⟩
  have hr10_val : s1.r .r10 = 1#64 := by
    rw [hr10_1]
    have hle : BitVec.ule (rc.regs .rcx) 0x3fffffff#64 = true := by
      show BitVec.ule (a.regs .rcx) 0x3fffffff#64 = true
      rw [hn_reg]
      simp only [BitVec.ule, w_toNat a.n (by omega), show (0x3fffffff#64 : W).toNat = 1073741823 from rfl,
        decide_eq_true_eq]
      exact hnb
    rw [hle]; rfl
  have hD_lt : D a.x a.y < 2 ^ 64 := by
    have := bounded_cell a.x a.y (by omega) (by omega); omega
  suffices hpath : ∃ t, Path layout rc (scalarFragBound a.m a.n) (NobleNative.entry rc) t ∧
      t.returned = some (readMem64Le a.stackMem0 a.sp) ∧
      t.r .rax = w (D a.x a.y) ∧
      restored a t = true ∧
      RoPreserved a (frameContract.space a.m) t.heap by
    obtain ⟨t, hp, hret, hrax, hrest, hro⟩ := hpath
    have hdone : t.returned.isSome = true := by rw [hret]; rfl
    obtain ⟨insns, hexec, hinsns⟩ := path_execRegionInsns hp (execRegionInsns_done hdone 0)
      (f := scalarFragBound a.m a.n) (by omega)
    have hrax_nat : (t.r .rax).toNat = D a.x a.y := by rw [hrax, w_toNat _ hD_lt]
    refine ⟨image_bound_ok, t, insns,
      fun f hf => execRegionInsns_more hexec hf,
      fun f hf => execRegionInsns_runMachine (execRegionInsns_more hexec hf),
      by simpa [scalarInsnBound] using hinsns,
      hrest,
      by rw [hrax_nat, scalar_eq],
      hrax_nat,
      by rw [hrax_nat]; exact D_optimal a.x a.y,
      hro.callerVisible_ro⟩
  by_cases hm0 : a.m = 0
  · -- Fast path: `m = 0` → `b032 → b05a → b065 → b18c` (5 fragments total, zero heap writes!)
    let c1 : Ctx := ⟨s1, [], []⟩
    have henv : Env layout rc c1 [64, 96] [] [] := by
      refine ⟨fun _ => hf1.2.2.1, hf1.2.2.2.1, ?_, (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [hs64]; rfl
      · rw [hs96]; rfl
    have hO : ∀ o ∈ stMZero.obls, o.Holds c1 := by
      rw [stMZero_obls]; intro o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · simp only [Obl.Holds, F.eval, E.eval, evalAluOp, c1, hr10_val, hrax1, hs96, Option.getD_some,
          show rc.regs = a.regs from rfl, hm_reg, hn_reg,
          evalCond_ule_w (by omega : a.m < 2^64) (by omega : a.n < 2^64),
          show decide (a.m ≤ a.n) = true from decide_eq_true hmn]
        rw [low8_setcc]; rfl
      · simp only [Obl.Holds, F.eval, E.eval, c1, hs64, Option.getD_some,
          show rc.regs = a.regs from rfl, hm_reg, hm0]
        rfl
    obtain ⟨s2, hp2, rel2⟩ := run_sound henv program_eq_scalarCodes hf1.1 hf1.2.1
      (by rw [show c1.s.pc = 0x32 from hpc1]; exact sym_mzero_ok.1) hO
    have hok2 := sym_mzero_ok
    have hf2 := rel_preserves_frame hf1 rel2
      hok2.2.2.2.2.1 hok2.2.2.2.2.2.1 hok2.2.2.2.2.2.2.1 hok2.2.2.2.2.2.2.2.1
      hok2.2.2.2.2.2.2.2.2.1 hok2.2.2.2.2.2.2.2.2.2.1 hok2.2.2.2.2.2.2.2.2.2.2.1
      hok2.2.2.2.2.2.2.2.2.2.2.2
    have h112 : s2.stack 112 = some (w a.n) := by
      rw [rel2.slots 112 _ hok2.2.2.2.1]
      simp only [E.eval, c1, hs96, Option.getD_some, show rc.regs = a.regs from rfl, hn_reg]
    have hheap2 : s2.heap = rc.heap0 := by rw [rel2.heap, hok2.2.2.1]; exact hheap1
    obtain ⟨u, hp3, _, hret, hrax, hheap3, hrest⟩ :=
      step_b18c hv_rc (by rw [rel2.pc, hok2.2.1]) hf2 h112
    have hD_m0 : D a.x a.y = a.n := by
      have hxnil : a.x = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hxnil, nil_D, hy]
    refine ⟨u, Path.mono (Path.cat (Path.cat hp0 hp2) hp3) (by unfold scalarFragBound; omega),
      hret, by rw [hrax, hD_m0], hrest, by rw [hheap3, hheap2]; exact RoPreserved.refl a _⟩
  · -- General path: `1 ≤ m ≤ n` → `enter_seed` → `seed_loop` → `seed_exit` → `outer_loop` → `outer_exit` → `b18c`
    have hm1 : 1 ≤ a.m := by omega
    have hn1 : 1 ≤ a.n := by omega
    have hloc0 := locate_hdr hv (k := 0) (n := 8) (by decide) (by decide)
    have hloc8 := locate_hdr hv (k := 8) (n := 8) (by decide) (by decide)
    have hload_xo : NobleNative.loadAt rc s1 a.ctx 8 = some (w a.xo) := by
      have h0 : a.ctx + w 0 = a.ctx := by simp [w]
      rw [h0] at hloc0
      simp only [NobleNative.loadAt, rc, toCall, hloc0, hheap1]
      have hbytes : ∀ k, k < 8 → (heap0 (frameContract.space a.m) a)[0 + k]? =
          some (some ((w a.xo >>> (8 * k)).toNat.toUInt8)) := fun k hk => by
        rw [Nat.zero_add]; exact heap0_hdr _ a hk
      have he := NobleNative.Refine.loadBytes_eight hbytes
      have hrt := roundtrip8 0 (w a.xo) (Array.replicate 8 none) (by simp)
      have hbytes2 : ∀ k, k < 8 → (writeBytes 0 (w a.xo) 8 (Array.replicate 8 none))[0 + k]? =
          some (some ((w a.xo >>> (8 * k)).toNat.toUInt8)) := fun k hk =>
        writeBytes_get_written 0 (w a.xo) 8 _ k hk (by simp)
      rw [NobleNative.Refine.loadBytes_eight hbytes2] at hrt
      rw [he, hrt]
    have hload_yo : NobleNative.loadAt rc s1 (a.ctx + 8#64) 8 = some (w a.yo) := by
      simp only [NobleNative.loadAt, rc, toCall, show (8#64 : W) = w 8 from rfl, hloc8, hheap1]
      have hbytes : ∀ k, k < 8 → (heap0 (frameContract.space a.m) a)[8 + k]? =
          some (some ((w a.yo >>> (8 * k)).toNat.toUInt8)) := fun k hk => heap0_hdr8 _ a hk
      have he := NobleNative.Refine.loadBytes_eight hbytes
      have hrt := roundtrip8 0 (w a.yo) (Array.replicate 8 none) (by simp)
      have hbytes2 : ∀ k, k < 8 → (writeBytes 0 (w a.yo) 8 (Array.replicate 8 none))[0 + k]? =
          some (some ((w a.yo >>> (8 * k)).toNat.toUInt8)) := fun k hk =>
        writeBytes_get_written 0 (w a.yo) 8 _ k hk (by simp)
      rw [NobleNative.Refine.loadBytes_eight hbytes2] at hrt
      rw [he, hrt]
    let c1 : Ctx := ⟨s1, [w a.xo, w a.yo], []⟩
    have henv1 : Env layout rc c1 [64, 96] enterSeedLoads [] := by
      refine ⟨fun _ => hf1.2.2.1, hf1.2.2.2.1, ?_, ?_, (fun _ _ _ h => by cases h)⟩
      · intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · rw [hs64]; rfl
        · rw [hs96]; rfl
      · intro i e n hget
        match i with
        | 0 =>
          simp only [enterSeedLoads, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
          rcases hget with ⟨rfl, rfl⟩
          simp only [E.eval, c1, hr8_1, show rc.regs .rdi = a.ctx from rfl]
          exact hload_xo
        | 1 =>
          simp only [enterSeedLoads, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq, Prod.mk.injEq] at hget
          rcases hget with ⟨rfl, rfl⟩
          simp only [E.eval, c1, evalAluOp, hr8_1, show rc.regs .rdi = a.ctx from rfl]
          exact hload_yo
        | _ + 2 => simp [enterSeedLoads] at hget
    have hO1 : ∀ o ∈ stEnterSeed.obls, o.Holds c1 := by
      rw [stEnterSeed_obls]; intro o ho
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · simp only [Obl.Holds, F.eval, E.eval, evalAluOp, c1, hr10_val, hrax1, hs96, Option.getD_some,
          show rc.regs = a.regs from rfl, hm_reg, hn_reg,
          evalCond_ule_w (by omega : a.m < 2^64) (by omega : a.n < 2^64),
          show decide (a.m ≤ a.n) = true from decide_eq_true hmn]
        rw [low8_setcc]; rfl
      · simp only [Obl.Holds, F.eval, E.eval, c1, hs64, Option.getD_some,
          show rc.regs = a.regs from rfl, hm_reg,
          show (0#64 : W) = w 0 from rfl,
          evalCond_ne_w (by omega : a.m < 2^64) (by decide : 0 < 2^64)]
        simp [hm0]
    obtain ⟨s2, hp2, rel2⟩ := run_sound henv1 program_eq_scalarCodes hf1.1 hf1.2.1
      (by rw [show c1.s.pc = 0x32 from hpc1]; exact sym_enter_seed_ok.1) hO1
    obtain ⟨_, hpc2, hw2, hr8_2s, hr14_2s, h80_2s, h104_2s,
      en8, en16, en24, en32, en40, en48, en64, en96⟩ := sym_enter_seed_ok
    have hf2 := rel_preserves_frame hf1 rel2 en8 en16 en24 en32 en40 en48 en64 en96
    have hheap2 : s2.heap = rc.heap0 := by rw [rel2.heap, hw2]; exact hheap1
    have hr8_2 : s2.r .r8 = w 0 := by
      rw [rel2.regs .r8]; dsimp only [NobleNative.Sym.Regs.get]; rw [hr8_2s]; rfl
    have hr14_2 : s2.r .r14 = a.base := by
      rw [rel2.regs .r14]; dsimp only [NobleNative.Sym.Regs.get]; rw [hr14_2s]
      simp only [E.eval, evalAluOp, c1, hr8_1]; rfl
    have h80_2 : s2.stack 80 = some a.xptr := by
      rw [rel2.slots 80 _ h80_2s]
      simp only [E.eval, evalAluOp, c1, hr9_1, List.getD_cons_zero]; rfl
    have h104_2 : s2.stack 104 = some a.yptr := by
      rw [rel2.slots 104 _ h104_2s]
      simp only [E.eval, evalAluOp, c1, hr9_1, List.getD_cons_succ, List.getD_cons_zero]; rfl
    obtain ⟨s3, hp3, hpc3, hf3, hro3, hr8_3, hr14_3, h80_3, h104_3, hrow3⟩ :=
      seed_loop_run hv a.m 0 s2 (by omega) (Nat.zero_le _) (by rw [rel2.pc, hpc2]) hf2
        (by rw [hheap2]; exact RoPreserved.refl a _) hr8_2 hr14_2 h80_2 h104_2
        (fun _ hj => absurd hj (Nat.not_lt_zero _))
    -- Seed exit (`0x97 → 0xbe → 0xca`, 2 frags)
    let c3 : Ctx := ⟨s3, [], []⟩
    have henv3 : Env layout rc c3 [64] [] [] := by
      refine ⟨fun _ => hf3.2.2.1, hf3.2.2.2.1, ?_, (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      intro q hq; simp at hq; subst hq; rw [hf3.s64]; rfl
    have hO3 : ∀ o ∈ stSeedExit.obls, o.Holds c3 := by
      rw [stSeedExit_obls]; intro o ho; simp at ho; subst ho
      simp only [Obl.Holds, F.eval, E.eval, c3, hr8_3, hf3.s64, Option.getD_some,
        hm_reg, evalCond_uge_w (by omega : a.m < 2^64) (by omega : a.m < 2^64)]
      simp
    obtain ⟨s4, hp4, rel4⟩ := run_sound henv3 program_eq_scalarCodes hf3.1 hf3.2.1
      (by rw [show c3.s.pc = 0x97 from hpc3]; exact sym_seed_exit_ok.1) hO3
    obtain ⟨_, hpc4, hr14_4s, _, _, hw4, h88_4s,
      sn8, sn16, sn24, sn32, sn40, sn48, sn64, sn80, sn96, sn104⟩ := sym_seed_exit_ok
    have hf4 := rel_preserves_frame hf3 rel4 sn8 sn16 sn24 sn32 sn40 sn48 sn64 sn96
    have hheap4 : s4.heap = s3.heap := by rw [rel4.heap, hw4]; rfl
    have hr14_4 : s4.r .r14 = a.base := by
      rw [rel4.regs .r14]; dsimp only [NobleNative.Sym.Regs.get]; rw [hr14_4s]; exact hr14_3
    have h80_4 : s4.stack 80 = some a.xptr := by rw [rel4.keep 80 (by decide) (by decide) sn80]; exact h80_3
    have h88_4 : s4.stack 88 = some (w 0) := by rw [rel4.slots 88 _ h88_4s]; rfl
    have h104_4 : s4.stack 104 = some a.yptr := by rw [rel4.keep 104 (by decide) (by decide) sn104]; exact h104_3
    obtain ⟨s5, hp5, hpc5, hf5, hro5, hr13_5, h88_5⟩ :=
      outer_loop_run hv a.n 0 s4 (by omega) (Nat.zero_le _) (by rw [rel4.pc, hpc4]) hf4
        (by rw [hheap4]; exact hro3) hr14_4 (fun h => by omega) h80_4 h88_4 h104_4
        (by rw [hheap4]; exact hrow3)
    -- Outer exit (`0xca → 0x188 → 0x18c`, 2 frags)
    let c5 : Ctx := ⟨s5, [], []⟩
    have henv5 : Env layout rc c5 [88, 96] [] [] := by
      refine ⟨fun _ => hf5.2.2.1, hf5.2.2.2.1, ?_, (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [h88_5]; rfl
      · rw [hf5.s96]; rfl
    have hO5 : ∀ o ∈ stOuterExit.obls, o.Holds c5 := by
      rw [stOuterExit_obls]; intro o ho; simp at ho; subst ho
      simp only [Obl.Holds, F.eval, E.eval, c5, h88_5, hf5.s96, Option.getD_some,
        hn_reg, evalCond_uge_w (by omega : a.n < 2^64) (by omega : a.n < 2^64)]
      simp
    obtain ⟨s6, hp6, rel6⟩ := run_sound henv5 program_eq_scalarCodes hf5.1 hf5.2.1
      (by rw [show c5.s.pc = 0xca from hpc5]; exact sym_outer_exit_ok.1) hO5
    obtain ⟨_, hpc6, hw6, h112_6s, xn8, xn16, xn24, xn32, xn40, xn48, xn64, xn96⟩ := sym_outer_exit_ok
    have hf6 := rel_preserves_frame hf5 rel6 xn8 xn16 xn24 xn32 xn40 xn48 xn64 xn96
    have h112_6 : s6.stack 112 = some (w (D a.x a.y)) := by
      rw [rel6.slots 112 _ h112_6s]
      exact congrArg some (hr13_5 hn1)
    have hheap6 : s6.heap = s5.heap := by rw [rel6.heap, hw6]; rfl
    obtain ⟨u, hp7, _, hret, hrax, hheap7, hrest⟩ :=
      step_b18c hv_rc (by rw [rel6.pc, hpc6]) hf6 h112_6
    have hall := Path.cat (Path.cat (Path.cat (Path.cat (Path.cat (Path.cat hp0 hp2) hp3) hp4) hp5) hp6) hp7
    refine ⟨u, Path.mono hall (by unfold scalarFragBound; omega), hret, hrax, hrest,
      by rw [hheap7, hheap6]; exact hro5⟩

/-- Fail-closed admission refusal for out-of-range lengths (`n > 1073741823 ∨ m > n`):
returns `-1` (`0xffffffffffffffff#64`) in `≤ 3` fragments (`≤ 48` native instructions)
with zero heap writes and full register/stack restoration. -/
theorem reject_run {a : Call} {space : Nat}
    (hv : NobleNative.valid layout (toCall space a) = true)
    (hbad : 1073741823 < (a.regs .rcx).toNat ∨ (a.regs .rcx).toNat < (a.regs .rdx).toNat) :
    let rc := toCall space a
    ImageBound layout (imageBytes layout.image) = true ∧
    ∃ t insns,
      (∀ f, 3 ≤ f → execRegionInsns layout rc f (NobleNative.entry rc) = some (t, insns)) ∧
      insns ≤ 3 * maxFragInsns layout ∧
      restored a t = true ∧
      t.r .rax = 0xffffffffffffffff#64 ∧
      t.heap = rc.heap0 := by
  intro rc
  obtain ⟨s1, hp0, hpc1, hok1, hlive1, hheap1, hrbp1, hrsp1, _, _, hrax1, hr10_1,
    hs8, hs16, hs24, hs32, hs40, hs48, hs64, hs96⟩ := step_b000 hv
  have hf1 : FrameInv a s1 :=
    ⟨hok1, hlive1, hrbp1, hrsp1, hs8, hs16, hs24, hs32, hs40, hs48, hs64, hs96⟩
  let c1 : Ctx := ⟨s1, [], []⟩
  have henv : Env layout rc c1 [64, 96] [] [] := by
    refine ⟨fun _ => hf1.2.2.1, hf1.2.2.2.1, ?_, (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [hs64]; rfl
    · rw [hs96]; rfl
  have hO : ∀ o ∈ stReject.obls, o.Holds c1 := by
    rw [stReject_obls]; intro o ho; simp at ho; subst ho
    simp only [Obl.Holds, F.eval, E.eval, evalAluOp, c1, hr10_1, hrax1, hs96, Option.getD_some,
      evalCond_test_eq_zero, beq_iff_eq]
    rw [low8_setcc]
    rcases hbad with hnbad | hmbad
    · have hfalse : BitVec.ule (rc.regs .rcx) 0x3fffffff#64 = false := by
        show BitVec.ule (a.regs .rcx) 0x3fffffff#64 = false
        simp only [BitVec.ule, show (0x3fffffff#64 : W).toNat = 1073741823 from rfl,
          decide_eq_false_iff_not]
        omega
      rw [hfalse]
      simp
    · have hfalse : evalCond .ule (flagsOfSub (rc.regs .rdx) (rc.regs .rcx)) = false := by
        show evalCond .ule (flagsOfSub (a.regs .rdx) (a.regs .rcx)) = false
        have h1 : a.regs .rdx = w (a.regs .rdx).toNat :=
          BitVec.eq_of_toNat_eq (by rw [w_toNat _ (a.regs .rdx).isLt])
        have h2 : a.regs .rcx = w (a.regs .rcx).toNat :=
          BitVec.eq_of_toNat_eq (by rw [w_toNat _ (a.regs .rcx).isLt])
        rw [h1, h2, evalCond_ule_w (a.regs .rdx).isLt (a.regs .rcx).isLt]
        simp [show ¬ ((a.regs .rdx).toNat ≤ (a.regs .rcx).toNat) by omega]
      rw [hfalse]
      simp
  obtain ⟨s2, hp2, rel2⟩ := run_sound henv program_eq_scalarCodes hf1.1 hf1.2.1
    (by rw [show c1.s.pc = 0x32 from hpc1]; exact sym_reject_ok.1) hO
  have hok2 := sym_reject_ok
  have hf2 := rel_preserves_frame hf1 rel2
    hok2.2.2.2.2.1 hok2.2.2.2.2.2.1 hok2.2.2.2.2.2.2.1 hok2.2.2.2.2.2.2.2.1
    hok2.2.2.2.2.2.2.2.2.1 hok2.2.2.2.2.2.2.2.2.2.1 hok2.2.2.2.2.2.2.2.2.2.2.1
    hok2.2.2.2.2.2.2.2.2.2.2.2
  have h112 : s2.stack 112 = some 0xffffffffffffffff#64 := rel2.slots 112 _ hok2.2.2.2.1
  have hheap2 : s2.heap = rc.heap0 := by rw [rel2.heap, hok2.2.2.1]; exact hheap1
  obtain ⟨u, hp3, _, hret, hrax, hheap3, hrest⟩ :=
    step_b18c hv (by rw [rel2.pc, hok2.2.1]) hf2 h112
  have hall := Path.cat (Path.cat hp0 hp2) hp3
  have hdone : u.returned.isSome = true := by rw [hret]; rfl
  obtain ⟨insns, hexec, hinsns⟩ := path_execRegionInsns hall (execRegionInsns_done hdone 0)
    (f := 3) (by omega)
  refine ⟨image_bound_ok, u, insns, fun f hf => execRegionInsns_more hexec hf,
    by omega, hrest, hrax, by rw [hheap3, hheap2]⟩

/-! ## 8. Constructive Non-Vacuity Witnesses & Refusal Control -/

def witnessRegs (m n : Nat) : RegFile := fun r =>
  match r with
  | .rdi => 0x10000#64
  | .rsi => 0x40000#64
  | .rdx => w m
  | .rcx => w n
  | .rsp => 0x90008#64
  | .rbx => 0x1111#64
  | .rbp => 0x2222#64
  | .r12 => 0x3333#64
  | .r13 => 0x4444#64
  | .r14 => 0x5555#64
  | .r15 => 0x6666#64
  | _ => 0#64

def witnessStk : Mem := fun _ => 0x5A

/-- Witness 1 (`m = 0`, `n = 5`): empty shorter word hits the zero-heap-access fast path
and returns `5 = D [] "abcde"`. -/
theorem witness_empty_m :
    let a : Call := ⟨witnessRegs 0 5, witnessStk, #[97, 98, 99, 100, 101], 0, 0, 0, 5⟩
    let rc := toCall (frameContract.space a.m) a
    valid frameContract a = true ∧
    ∃ t insns,
      (∀ f, scalarFragBound a.m a.n ≤ f → execRegionInsns layout rc f (NobleNative.entry rc) = some (t, insns)) ∧
      insns ≤ scalarInsnBound a.m a.n ∧
      restored a t = true ∧
      (t.r .rax).toNat = 5 ∧
      NobleByteLev.Optimal a.x a.y (t.r .rax).toNat := by
  have hv : valid frameContract ⟨witnessRegs 0 5, witnessStk, #[97, 98, 99, 100, 101], 0, 0, 0, 5⟩ = true := by
    decide +kernel
  obtain ⟨_, t, insns, hexec, _, hinsns, hrest, _, hD, hopt, _⟩ := valid_run hv
  have hd5 : D ((#[97, 98, 99, 100, 101] : Array UInt8).toList.drop 0 |>.take 0)
      ((#[97, 98, 99, 100, 101] : Array UInt8).toList.drop 0 |>.take 5) = 5 := by decide
  exact ⟨hv, t, insns, hexec, hinsns, hrest, hD.trans hd5, hopt⟩

/-- Witness 2 (`"cat"` vs `"cut"`, `m = 3, n = 3`): returns exact optimal edit distance `1`. -/
theorem witness_cat_cut :
    let inp : Array UInt8 := #[99, 97, 116, 99, 117, 116]
    let a : Call := ⟨witnessRegs 3 3, witnessStk, inp, 0, 3, 3, 3⟩
    let rc := toCall (frameContract.space a.m) a
    valid frameContract a = true ∧
    ∃ t insns,
      (∀ f, scalarFragBound a.m a.n ≤ f → execRegionInsns layout rc f (NobleNative.entry rc) = some (t, insns)) ∧
      insns ≤ scalarInsnBound a.m a.n ∧
      restored a t = true ∧
      (t.r .rax).toNat = 1 ∧
      NobleByteLev.Optimal a.x a.y (t.r .rax).toNat := by
  have hv : valid frameContract ⟨witnessRegs 3 3, witnessStk, #[99, 97, 116, 99, 117, 116], 0, 3, 3, 3⟩ = true := by
    decide +kernel
  obtain ⟨_, t, insns, hexec, _, hinsns, hrest, _, hD, hopt, _⟩ := valid_run hv
  have hd1 : D ([99, 97, 116] : List UInt8) [99, 117, 116] = 1 := by decide
  exact ⟨hv, t, insns, hexec, hinsns, hrest, by simpa [Call.x, Call.y, hd1] using hD, hopt⟩

/-- Witness 3 (`"kitten"` vs `"sitting"`, `m = 6, n = 7`): returns exact optimal edit distance `3`. -/
theorem witness_kitten_sitting :
    let inp : Array UInt8 := #[107, 105, 116, 116, 101, 110, 115, 105, 116, 116, 105, 110, 103]
    let a : Call := ⟨witnessRegs 6 7, witnessStk, inp, 0, 6, 6, 7⟩
    let rc := toCall (frameContract.space a.m) a
    valid frameContract a = true ∧
    ∃ t insns,
      (∀ f, scalarFragBound a.m a.n ≤ f → execRegionInsns layout rc f (NobleNative.entry rc) = some (t, insns)) ∧
      insns ≤ scalarInsnBound a.m a.n ∧
      restored a t = true ∧
      (t.r .rax).toNat = 3 ∧
      NobleByteLev.Optimal a.x a.y (t.r .rax).toNat := by
  have hv : valid frameContract
      ⟨witnessRegs 6 7, witnessStk, #[107, 105, 116, 116, 101, 110, 115, 105, 116, 116, 105, 110, 103],
        0, 6, 6, 7⟩ = true := by
    decide +kernel
  obtain ⟨_, t, insns, hexec, _, hinsns, hrest, _, hD, hopt, _⟩ := valid_run hv
  have hd3 : D ([107, 105, 116, 116, 101, 110] : List UInt8)
      [115, 105, 116, 116, 105, 110, 103] = 3 := by decide
  exact ⟨hv, t, insns, hexec, hinsns, hrest, by simpa [Call.x, Call.y, hd3] using hD, hopt⟩

/-- Negative / Refusal Control (`m = 5 > n = 3`): rejected fail-closed with `RAX = -1` in `≤ 3`
fragments and zero heap writes. -/
theorem witness_reject_m_gt_n :
    let a : Call := ⟨witnessRegs 5 3, witnessStk, #[97, 98, 99, 100, 101], 0, 0, 5, 3⟩
    let rc := toCall 64 a
    NobleNative.valid layout rc = true ∧
    ∃ t insns,
      (∀ f, 3 ≤ f → execRegionInsns layout rc f (NobleNative.entry rc) = some (t, insns)) ∧
      insns ≤ 3 * maxFragInsns layout ∧
      restored a t = true ∧
      t.r .rax = 0xffffffffffffffff#64 ∧
      t.heap = rc.heap0 := by
  have hv : NobleNative.valid layout
      (toCall 64 ⟨witnessRegs 5 3, witnessStk, #[97, 98, 99, 100, 101], 0, 0, 5, 3⟩) = true := by
    decide +kernel
  obtain ⟨_, t, insns, hexec, hinsns, hrest, hrax, hheap⟩ :=
    reject_run hv (Or.inr (by decide))
  exact ⟨hv, t, insns, hexec, hinsns, hrest, hrax, hheap⟩

end NobleByteLev.Scalar
