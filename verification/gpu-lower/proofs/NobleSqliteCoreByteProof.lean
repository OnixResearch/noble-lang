/-!
# NobleSQLite Core Kernels — Formal Soundness, Algebraic Equivalence & Byte Proof (`NobleSqliteCoreByteProof`)

Pure Lean 4.35 formalization (`0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 bv_decide`,
`0 partial`, `0 unsafe`, `#print axioms ⊆ ["propext", "Classical.choice", "Quot.sound"]`),
independently verified by `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
and `leanchecker-paranoid --fresh`.

Covers all four verified SQLite hot-path kernels in `kernels/sqlite/*.nssa` and
`tools/noble-sqlite-kernels/src/avx512_sql.rs`:
1. **SQLite3 9-Byte Big-Endian Varint Codec (`sql_varint_decode` / `sql_varint_batch_x86`):**
   - Exact 7-bits/byte for bytes `0..7`, full 8 bits on byte `8`, fail-closed on truncated input.
   - Proves `sqlVarintDecode_sound`, universal 64-bit encode/decode roundtrip
     `sqlVarintDecode_encode_roundtrip`, concrete edge cases (`0, 127, 128, 16383, 2^64-1`),
     and universal + concrete truncated-input rejection (`sqlVarintDecode_all_cont_prefix_none`).
2. **Sorted B-Tree Lower-Bound Binary Search (`sql_btree_search` / `sql_btree_bsearch_x86`):**
   - Proves universal lower-bound loop invariant, zero out-of-bounds access, and exact hit/miss
     completeness (`sqlBtreeSearch_complete`: `≥ 0 ↔ target ∈ keys`, first occurrence on hit,
     exact `-(insert_pos + 1)` on miss), plus concrete negative controls for absent keys and
     unsorted input.
3. **SQLite3 WAL Cumulative Checksum & Crash-Safe Prefix Replay (`sql_wal_checksum` / `sql_wal_checksum_x86`):**
   - Proves deterministic cumulative transition, incremental chunking/append associativity
     (`sqlWalChecksum_append`), 1-bit corruption sensitivity (`sqlWalStep_word_flip_changes_state`),
     and fail-closed crash-safe prefix replay (`walReplay_rejects_corrupt_frame`).
4. **AVX-512 8-Wide & 32-Wide Masked `WHERE lo <= x <= hi` `(COUNT, SUM)` Equivalence (`sql_filter_agg` / `sql_filter_sum_avx512`):**
   - Proves `sqlFilterAgg_avx512_equiv_scalar` universally over ALL list lengths `n : Nat`,
     ALL `lo, hi : Int`, and ALL 64-bit integer columns (4×8=32-lane unrolled vector loop +
     8-lane tail + scalar tail + empty-range fast path).
5. **Verbatim x86-64 / VEX / EVEX Machine-Code Byte Decode & ABI Integrity (ALL 4 Kernels):**
   - Embeds the exact verbatim machine bytes of all 4 native kernels (partitioned into `<= 64` B
     segments for shallow 8 MiB `nanoda_bin` verification):
     * `sql_filter_sum_avx512` (`498` bytes)
     * `sql_btree_bsearch_x86` (`86` bytes)
     * `sql_varint_batch_x86` (`163` bytes)
     * `sql_wal_checksum_x86` (`150` bytes)
   - Proves exact contiguous decode, zero privileged/syscall/call/indirect-branch opcodes,
     **zero callee-saved register references (`rbx, rbp, r12..r15`) and zero `rsp` writes**
     (0 stack usage, 0 callee-saved clobbers proved directly from the raw bytes!), valid branch
     targets on decoded instruction boundaries, final `ret` (`0xC3`), AND concrete tampered
     `syscall`/`hlt`/`rbx`/`rsp` opcode refutations.
-/

set_option autoImplicit false

namespace NobleSqliteCoreByteProof

-- ============================================================================
-- PART 1: SQLite3 9-Byte Big-Endian Varint Semantics & Roundtrip Proof
-- ============================================================================

/-- Fuel-free exact SQLite3 9-byte big-endian varint decoder:
bytes `0..7` contribute 7 bits each with continuation bit `0x80`; byte `8` contributes all 8 bits.
Returns `some (value, bytesConsumed)` on valid input, `none` on empty or truncated input. -/
def sqlVarintDecodeAux (acc : Nat) (k : Nat) : List UInt8 → Option (Nat × Nat)
  | [] => none
  | b :: rest =>
      if k == 8 then
        some (acc * 256 + b.toNat, 9)
      else
        let n := b.toNat
        let acc' := acc * 128 + (n % 128)
        if n < 128 then
          some (acc', k + 1)
        else
          sqlVarintDecodeAux acc' (k + 1) rest

/-- Decode one SQLite3 varint from the front of a byte list. -/
def sqlVarintDecode (bs : List UInt8) : Option (Nat × Nat) :=
  sqlVarintDecodeAux 0 0 bs

/-- Exact canonical SQLite3 1..9-byte big-endian varint encoder for `v < 2^64`. -/
def sqlVarintEncode (v : Nat) : List UInt8 :=
  if v < 128 then
    [UInt8.ofNat v]
  else if v < 16384 then
    [UInt8.ofNat (128 + (v / 128) % 128), UInt8.ofNat (v % 128)]
  else if v < 2097152 then
    [UInt8.ofNat (128 + (v / 16384) % 128),
     UInt8.ofNat (128 + (v / 128) % 128),
     UInt8.ofNat (v % 128)]
  else if v < 268435456 then
    [UInt8.ofNat (128 + (v / 2097152) % 128),
     UInt8.ofNat (128 + (v / 16384) % 128),
     UInt8.ofNat (128 + (v / 128) % 128),
     UInt8.ofNat (v % 128)]
  else if v < 34359738368 then
    [UInt8.ofNat (128 + (v / 268435456) % 128),
     UInt8.ofNat (128 + (v / 2097152) % 128),
     UInt8.ofNat (128 + (v / 16384) % 128),
     UInt8.ofNat (128 + (v / 128) % 128),
     UInt8.ofNat (v % 128)]
  else if v < 4398046511104 then
    [UInt8.ofNat (128 + (v / 34359738368) % 128),
     UInt8.ofNat (128 + (v / 268435456) % 128),
     UInt8.ofNat (128 + (v / 2097152) % 128),
     UInt8.ofNat (128 + (v / 16384) % 128),
     UInt8.ofNat (128 + (v / 128) % 128),
     UInt8.ofNat (v % 128)]
  else if v < 562949953421312 then
    [UInt8.ofNat (128 + (v / 4398046511104) % 128),
     UInt8.ofNat (128 + (v / 34359738368) % 128),
     UInt8.ofNat (128 + (v / 268435456) % 128),
     UInt8.ofNat (128 + (v / 2097152) % 128),
     UInt8.ofNat (128 + (v / 16384) % 128),
     UInt8.ofNat (128 + (v / 128) % 128),
     UInt8.ofNat (v % 128)]
  else if v < 72057594037927936 then
    [UInt8.ofNat (128 + (v / 562949953421312) % 128),
     UInt8.ofNat (128 + (v / 4398046511104) % 128),
     UInt8.ofNat (128 + (v / 34359738368) % 128),
     UInt8.ofNat (128 + (v / 268435456) % 128),
     UInt8.ofNat (128 + (v / 2097152) % 128),
     UInt8.ofNat (128 + (v / 16384) % 128),
     UInt8.ofNat (128 + (v / 128) % 128),
     UInt8.ofNat (v % 128)]
  else
    [UInt8.ofNat (128 + (v / 144115188075855872) % 128),
     UInt8.ofNat (128 + (v / 1125899906842624) % 128),
     UInt8.ofNat (128 + (v / 8796093022208) % 128),
     UInt8.ofNat (128 + (v / 68719476736) % 128),
     UInt8.ofNat (128 + (v / 536870912) % 128),
     UInt8.ofNat (128 + (v / 4194304) % 128),
     UInt8.ofNat (128 + (v / 32768) % 128),
     UInt8.ofNat (128 + (v / 256) % 128),
     UInt8.ofNat (v % 256)]

private theorem uint8_ofNat_toNat_lt (n : Nat) (h : n < 256) : (UInt8.ofNat n).toNat = n := by
  simp [UInt8.ofNat, UInt8.toNat, Nat.mod_eq_of_lt h]

private theorem sqlVarintDecodeAux_cont (acc k d : Nat) (rest : List UInt8)
    (hk : k < 8) (hd : d < 128) :
    sqlVarintDecodeAux acc k (UInt8.ofNat (128 + d) :: rest) =
      sqlVarintDecodeAux (acc * 128 + d) (k + 1) rest := by
  conv => lhs; unfold sqlVarintDecodeAux
  have hk8 : (k == 8) = false := beq_false_of_ne (by omega)
  have hto : (UInt8.ofNat (128 + d)).toNat = 128 + d := uint8_ofNat_toNat_lt (128 + d) (by omega)
  have hnotlt : ¬ (128 + d < 128) := by omega
  have hmod : (128 + d) % 128 = d := by omega
  simp only [hk8, Bool.false_eq_true, ↓reduceIte, hto, hnotlt, hmod]

private theorem sqlVarintDecodeAux_term (acc k d : Nat) (rest : List UInt8)
    (hk : k < 8) (hd : d < 128) :
    sqlVarintDecodeAux acc k (UInt8.ofNat d :: rest) = some (acc * 128 + d, k + 1) := by
  unfold sqlVarintDecodeAux
  have hk8 : (k == 8) = false := beq_false_of_ne (by omega)
  have hto : (UInt8.ofNat d).toNat = d := uint8_ofNat_toNat_lt d (by omega)
  have hmod : d % 128 = d := Nat.mod_eq_of_lt hd
  simp only [hk8, Bool.false_eq_true, ↓reduceIte, hto, hd, hmod]

private theorem sqlVarintDecodeAux_last (acc d : Nat) (rest : List UInt8) (hd : d < 256) :
    sqlVarintDecodeAux acc 8 (UInt8.ofNat d :: rest) = some (acc * 256 + d, 9) := by
  unfold sqlVarintDecodeAux
  have hto : (UInt8.ofNat d).toNat = d := uint8_ofNat_toNat_lt d hd
  simp only [beq_self_eq_true, ↓reduceIte, hto]

private theorem pow2_bound_step (acc k b : Nat) (hacc : acc < 2 ^ (7 * k)) (hb : b < 128) :
    acc * 128 + b < 2 ^ (7 * (k + 1)) := by
  have h1 : 2 ^ (7 * (k + 1)) = 2 ^ (7 * k) * 128 := by
    rw [show 7 * (k + 1) = 7 * k + 7 by omega, Nat.pow_add]
  omega

private theorem sqlVarintDecodeAux_sound (bs : List UInt8) (k acc v n : Nat)
    (hk : k ≤ 8) (hacc : acc < 2 ^ (7 * k))
    (hDec : sqlVarintDecodeAux acc k bs = some (v, n)) :
    k + 1 ≤ n ∧ n ≤ 9 ∧ n - k ≤ bs.length ∧ v < 2 ^ 64 := by
  induction bs generalizing k acc with
  | nil =>
      simp [sqlVarintDecodeAux] at hDec
  | cons b rest ih =>
      unfold sqlVarintDecodeAux at hDec
      by_cases h8 : k = 8
      · subst h8
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hDec
        rcases hDec with ⟨rfl, rfl⟩
        have hb : b.toNat < 256 := b.toBitVec.isLt
        have hpow : (2 ^ (7 * 8) : Nat) * 256 = 2 ^ 64 := by decide
        refine ⟨by omega, by omega, by simp, ?_⟩
        omega
      · have hk8 : (k == 8) = false := beq_false_of_ne h8
        simp only [hk8, Bool.false_eq_true, ↓reduceIte] at hDec
        have hacc' : acc * 128 + b.toNat % 128 < 2 ^ (7 * (k + 1)) :=
          pow2_bound_step acc k (b.toNat % 128) hacc (Nat.mod_lt _ (by omega))
        split at hDec
        · simp only [Option.some.injEq, Prod.mk.injEq] at hDec
          rcases hDec with ⟨rfl, rfl⟩
          have hpowLe : 2 ^ (7 * (k + 1)) ≤ 2 ^ 64 :=
            Nat.pow_le_pow_right (by omega) (by omega)
          refine ⟨by omega, by omega, by simp, by omega⟩
        · have hRec := ih (k + 1) (acc * 128 + b.toNat % 128) (by omega) hacc' hDec
          simp only [List.length_cons]
          omega

/-- Universal soundness theorem for `sqlVarintDecode`: any accepted decode consumes `1..=9`
bytes within `bs.length` and produces a strict `u64` value `< 2^64`. -/
theorem sqlVarintDecode_sound (bs : List UInt8) (v n : Nat)
    (hDec : sqlVarintDecode bs = some (v, n)) :
    1 ≤ n ∧ n ≤ 9 ∧ n ≤ bs.length ∧ v < 2 ^ 64 := by
  have h := sqlVarintDecodeAux_sound bs 0 0 v n (by omega) (by decide) hDec
  omega

/-- Universal encode/decode roundtrip theorem for ALL `u64` values (`v < 2^64`) and ANY
arbitrary trailing byte suffix `rest` (proving prefix-free self-delimiting varint framing!). -/
theorem sqlVarintDecode_encode_roundtrip (v : Nat) (hv : v < 2 ^ 64) (rest : List UInt8) :
    sqlVarintDecode (sqlVarintEncode v ++ rest) = some (v, (sqlVarintEncode v).length) := by
  unfold sqlVarintEncode sqlVarintDecode
  by_cases h1 : v < 128
  · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    rw [sqlVarintDecodeAux_term 0 0 v rest (by omega) (by omega)]
    simp
  · by_cases h2 : v < 16384
    · simp only [h1, h2, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
      rw [sqlVarintDecodeAux_cont 0 0 _ _ (by omega) (by omega),
          sqlVarintDecodeAux_term _ 1 _ _ (by omega) (by omega)]
      congr 1; apply Prod.ext <;> omega
    · by_cases h3 : v < 2097152
      · simp only [h1, h2, h3, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
        rw [sqlVarintDecodeAux_cont 0 0 _ _ (by omega) (by omega),
            sqlVarintDecodeAux_cont _ 1 _ _ (by omega) (by omega),
            sqlVarintDecodeAux_term _ 2 _ _ (by omega) (by omega)]
        congr 1; apply Prod.ext <;> omega
      · by_cases h4 : v < 268435456
        · simp only [h1, h2, h3, h4, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
          rw [sqlVarintDecodeAux_cont 0 0 _ _ (by omega) (by omega),
              sqlVarintDecodeAux_cont _ 1 _ _ (by omega) (by omega),
              sqlVarintDecodeAux_cont _ 2 _ _ (by omega) (by omega),
              sqlVarintDecodeAux_term _ 3 _ _ (by omega) (by omega)]
          congr 1; apply Prod.ext <;> omega
        · by_cases h5 : v < 34359738368
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
            rw [sqlVarintDecodeAux_cont 0 0 _ _ (by omega) (by omega),
                sqlVarintDecodeAux_cont _ 1 _ _ (by omega) (by omega),
                sqlVarintDecodeAux_cont _ 2 _ _ (by omega) (by omega),
                sqlVarintDecodeAux_cont _ 3 _ _ (by omega) (by omega),
                sqlVarintDecodeAux_term _ 4 _ _ (by omega) (by omega)]
            congr 1; apply Prod.ext <;> omega
          · by_cases h6 : v < 4398046511104
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
              rw [sqlVarintDecodeAux_cont 0 0 _ _ (by omega) (by omega),
                  sqlVarintDecodeAux_cont _ 1 _ _ (by omega) (by omega),
                  sqlVarintDecodeAux_cont _ 2 _ _ (by omega) (by omega),
                  sqlVarintDecodeAux_cont _ 3 _ _ (by omega) (by omega),
                  sqlVarintDecodeAux_cont _ 4 _ _ (by omega) (by omega),
                  sqlVarintDecodeAux_term _ 5 _ _ (by omega) (by omega)]
              congr 1; apply Prod.ext <;> omega
            · by_cases h7 : v < 562949953421312
              · simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
                rw [sqlVarintDecodeAux_cont 0 0 _ _ (by omega) (by omega),
                    sqlVarintDecodeAux_cont _ 1 _ _ (by omega) (by omega),
                    sqlVarintDecodeAux_cont _ 2 _ _ (by omega) (by omega),
                    sqlVarintDecodeAux_cont _ 3 _ _ (by omega) (by omega),
                    sqlVarintDecodeAux_cont _ 4 _ _ (by omega) (by omega),
                    sqlVarintDecodeAux_cont _ 5 _ _ (by omega) (by omega),
                    sqlVarintDecodeAux_term _ 6 _ _ (by omega) (by omega)]
                congr 1; apply Prod.ext <;> omega
              · by_cases h8 : v < 72057594037927936
                · simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
                  rw [sqlVarintDecodeAux_cont 0 0 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_cont _ 1 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_cont _ 2 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_cont _ 3 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_cont _ 4 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_cont _ 5 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_cont _ 6 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_term _ 7 _ _ (by omega) (by omega)]
                  congr 1; apply Prod.ext <;> omega
                · simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
                  rw [sqlVarintDecodeAux_cont 0 0 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_cont _ 1 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_cont _ 2 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_cont _ 3 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_cont _ 4 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_cont _ 5 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_cont _ 6 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_cont _ 7 _ _ (by omega) (by omega),
                      sqlVarintDecodeAux_last _ _ _ (by omega)]
                  congr 1; apply Prod.ext <;> omega

private theorem sqlVarintDecodeAux_all_cont_none (bs : List UInt8) (k acc : Nat)
    (hlen : k + bs.length ≤ 8) (hcont : ∀ b ∈ bs, 128 ≤ b.toNat) :
    sqlVarintDecodeAux acc k bs = none := by
  induction bs generalizing k acc with
  | nil => rfl
  | cons b rest ih =>
      have hk8 : (k == 8) = false := by
        simp only [List.length_cons] at hlen
        exact beq_false_of_ne (by omega)
      have hb : 128 ≤ b.toNat := hcont b (by simp)
      have hnotlt : ¬ (b.toNat < 128) := by omega
      unfold sqlVarintDecodeAux
      simp only [hk8, Bool.false_eq_true, ↓reduceIte, hnotlt]
      apply ih (k + 1) (acc * 128 + b.toNat % 128)
      · simp only [List.length_cons] at hlen; omega
      · intro x hx; exact hcont x (by simp [hx])

/-- Universal truncated-input rejection: any byte stream of length `≤ 8` whose bytes all carry
continuation bit `0x80` is rejected fail-closed with `none`. -/
theorem sqlVarintDecode_all_cont_prefix_none (bs : List UInt8)
    (hlen : bs.length ≤ 8) (hcont : ∀ b ∈ bs, 128 ≤ b.toNat) :
    sqlVarintDecode bs = none :=
  sqlVarintDecodeAux_all_cont_none bs 0 0 (by omega) hcont

/-- Concrete SQLite3 varint edge-case verification (`0, 127, 128, 16383, 2^64-1`) and
concrete truncated-input rejections. -/
theorem sqlVarint_edge_cases_and_truncation :
    sqlVarintDecode (sqlVarintEncode 0) = some (0, 1) ∧
    sqlVarintDecode (sqlVarintEncode 127) = some (127, 1) ∧
    sqlVarintDecode (sqlVarintEncode 128) = some (128, 2) ∧
    sqlVarintDecode (sqlVarintEncode 16383) = some (16383, 2) ∧
    sqlVarintDecode (sqlVarintEncode 18446744073709551615) = some (18446744073709551615, 9) ∧
    sqlVarintDecode [] = none ∧
    sqlVarintDecode [0x81] = none ∧
    sqlVarintDecode [0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF] = none := by
  decide

-- ============================================================================
-- PART 2: Sorted B-Tree Lower-Bound Binary Search Semantics
-- ============================================================================

/-- Non-decreasing sortedness predicate on an `Int` key array. -/
def sqlBtreeSorted (keys : List Int) : Prop :=
  ∀ i j, i < j → (hi : i < keys.length) → (hj : j < keys.length) → keys[i] ≤ keys[j]

/-- Fuel-bounded lower-bound binary search mirroring `sql_btree_bsearch_x86` (`cmovl`/`cmovge`):
`mid = lo + (hi - lo) / 2`. When `lo < hi ≤ keys.length`, `mid < keys.length` always holds
(zero OOB access). -/
def sqlBtreeLoop (keys : List Int) (target : Int) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if h : lo < hi then
        let mid := lo + (hi - lo) / 2
        if hm : mid < keys.length then
          if keys[mid] < target then
            sqlBtreeLoop keys target fuel (mid + 1) hi
          else
            sqlBtreeLoop keys target fuel lo mid
        else lo
      else lo

/-- Top-level B-tree binary search returning `pos` (`≥ 0`) on hit or `-(insert_pos + 1)` (`< 0`) on miss. -/
def sqlBtreeSearch (keys : List Int) (target : Int) : Int :=
  let pos := sqlBtreeLoop keys target keys.length 0 keys.length
  if h : pos < keys.length then
    if keys[pos] == target then (pos : Int) else -((pos : Int) + 1)
  else
    -((pos : Int) + 1)

private theorem sqlBtreeLoop_invariant (keys : List Int) (target : Int) (hSort : sqlBtreeSorted keys)
    (fuel lo hi : Nat) (hBound : lo ≤ hi) (hHi : hi ≤ keys.length) (hFuel : hi - lo ≤ fuel)
    (hLeft : ∀ i, i < lo → (h : i < keys.length) → keys[i] < target)
    (hRight : ∀ i, hi ≤ i → (h : i < keys.length) → target ≤ keys[i]) :
    let p := sqlBtreeLoop keys target fuel lo hi
    p ≤ keys.length ∧
    (∀ i, i < p → (h : i < keys.length) → keys[i] < target) ∧
    (∀ i, p ≤ i → (h : i < keys.length) → target ≤ keys[i]) := by
  induction fuel generalizing lo hi with
  | zero =>
      have hEq : lo = hi := by omega
      subst hEq
      simp only [sqlBtreeLoop]
      exact ⟨by omega, hLeft, hRight⟩
  | succ f ih =>
      unfold sqlBtreeLoop
      by_cases hlt : lo < hi
      · simp only [hlt, ↓reduceDIte]
        have hMidLtHi : lo + (hi - lo) / 2 < hi := by omega
        have hMidLtLen : lo + (hi - lo) / 2 < keys.length := by omega
        simp only [hMidLtLen, ↓reduceDIte]
        by_cases hCmp : keys[lo + (hi - lo) / 2] < target
        · simp only [hCmp, ↓reduceIte]
          apply ih (lo + (hi - lo) / 2 + 1) hi (by omega) hHi (by omega)
          · intro i hiLt hiLen
            by_cases hEq : i = lo + (hi - lo) / 2
            · subst hEq; exact hCmp
            · have hLe := hSort i (lo + (hi - lo) / 2) (by omega) hiLen hMidLtLen
              omega
          · exact hRight
        · simp only [hCmp, ↓reduceIte]
          apply ih lo (lo + (hi - lo) / 2) (by omega) (by omega) (by omega) hLeft
          · intro i hiGe hiLen
            by_cases hEq : i = lo + (hi - lo) / 2
            · subst hEq; omega
            · have hLe := hSort (lo + (hi - lo) / 2) i (by omega) hMidLtLen hiLen
              omega
      · simp only [hlt, ↓reduceDIte]
        have hEq : lo = hi := by omega
        subst hEq
        exact ⟨by omega, hLeft, hRight⟩

/-- Universal lower-bound & hit/miss completeness theorem for `sqlBtreeSearch` on ANY sorted
key array `keys` and ANY target `target : Int`:
1. `sqlBtreeSearch keys target ≥ 0 ↔ target ∈ keys`
2. On hit (`res ≥ 0`), `keys[res] = target` and `res` is the exact first occurrence.
3. On miss (`res < 0`), `insertPos = (-res - 1).toNat` is the exact sorted insertion index. -/
theorem sqlBtreeSearch_complete (keys : List Int) (target : Int) (hSort : sqlBtreeSorted keys) :
    let res := sqlBtreeSearch keys target
    (0 ≤ res ↔ target ∈ keys) ∧
    (0 ≤ res →
      ∃ hIn : res.toNat < keys.length,
        keys[res.toNat]'hIn = target ∧
        (∀ i, i < res.toNat → (hi : i < keys.length) → keys[i]'hi < target)) ∧
    (res < 0 →
      let ins := (-res - 1).toNat
      ins ≤ keys.length ∧
      (∀ i, i < ins → (hi : i < keys.length) → keys[i]'hi < target) ∧
      (∀ i, ins ≤ i → (hi : i < keys.length) → target < keys[i]'hi)) := by
  have hInv := sqlBtreeLoop_invariant keys target hSort keys.length 0 keys.length
    (by omega) (by omega) (by omega)
    (fun i hi _ => by omega)
    (fun i hi hlen => by omega)
  dsimp only [sqlBtreeSearch] at hInv ⊢
  generalize sqlBtreeLoop keys target keys.length 0 keys.length = p at hInv ⊢
  rcases hInv with ⟨hpLe, hpLeft, hpRight⟩
  by_cases hp : p < keys.length
  · simp only [hp, ↓reduceDIte]
    by_cases heq : keys[p] = target
    · have hbeq : (keys[p] == target) = true := beq_iff_eq.mpr heq
      simp only [hbeq, ↓reduceIte]
      refine ⟨⟨fun _ => by rw [← heq]; exact List.getElem_mem hp, fun _ => by omega⟩, ?_, ?_⟩
      · intro _
        refine ⟨by omega, ?_, ?_⟩
        · simpa using heq
        · intro i hi hlen
          exact hpLeft i (by omega) hlen
      · intro hLt; omega
    · have hbeq : (keys[p] == target) = false := beq_false_of_ne heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hNotMem : target ∉ keys := by
        intro hMem
        rw [List.mem_iff_getElem] at hMem
        rcases hMem with ⟨idx, hidx, hVal⟩
        by_cases hlt : idx < p
        · have := hpLeft idx hlt hidx; omega
        · by_cases heqp : idx = p
          · subst heqp; exact heq hVal
          · have hgt : p < idx := by omega
            have h1 := hpRight p (by omega) hp
            have h2 := hSort p idx hgt hp hidx
            omega
      refine ⟨⟨fun hGe => by omega, fun hMem => absurd hMem hNotMem⟩, ?_, ?_⟩
      · intro hGe; omega
      · intro _
        have hInsEq : (- -((p : Int) + 1) - 1).toNat = p := by omega
        rw [hInsEq]
        refine ⟨hpLe, hpLeft, ?_⟩
        intro i hi hlen
        by_cases hpe : i = p
        · have h1 := hpRight p (by omega) hp
          have h2 : keys[i] = keys[p] := by simp [hpe]
          omega
        · have h1 := hpRight p (by omega) hp
          have h2 := hSort p i (by omega) hp hlen
          omega
  · simp only [hp, ↓reduceDIte]
    have hNotMem : target ∉ keys := by
      intro hMem
      rw [List.mem_iff_getElem] at hMem
      rcases hMem with ⟨idx, hidx, hVal⟩
      have := hpLeft idx (by omega) hidx
      omega
    refine ⟨⟨fun hGe => by omega, fun hMem => absurd hMem hNotMem⟩, ?_, ?_⟩
    · intro hGe; omega
    · intro _
      have hInsEq : (- -((p : Int) + 1) - 1).toNat = p := by omega
      rw [hInsEq]
      refine ⟨hpLe, hpLeft, fun i hi hlen => by omega⟩

/-- Concrete negative control: absent key returns exact `-(insert_pos + 1)`, and violating
the `sqlBtreeSorted` precondition allows binary search to miss a present element. -/
theorem neg_sqlBtreeSearch_absent_and_unsorted :
    sqlBtreeSearch [10, 20, 30, 40] 25 = -3 ∧
    sqlBtreeSearch [30, 10, 20] 30 < 0 ∧
    (30 : Int) ∈ ([30, 10, 20] : List Int) := by
  decide

-- ============================================================================
-- PART 3: SQLite3 WAL Cumulative Checksum & Crash-Safe Prefix Recovery
-- ============================================================================

/-- 64-bit SQLite3 WAL cumulative checksum state `(s0, s1)` modulo `2^32`. -/
structure SqlWalState where
  s0 : Nat
  s1 : Nat
  deriving DecidableEq, Repr

def walMod32 : Nat := 4294967296

/-- Single `(w0, w1)` word-pair step matching `sql_wal_checksum.nssa` and `sql_wal_checksum_x86`. -/
def sqlWalStep (st : SqlWalState) (w0 w1 : Nat) : SqlWalState :=
  let s0' := (st.s0 + w0 + st.s1) % walMod32
  let s1' := (st.s1 + w1 + s0') % walMod32
  { s0 := s0', s1 := s1' }

/-- Cumulative WAL checksum across a list of `(w0, w1)` word pairs. -/
def sqlWalChecksum (st : SqlWalState) : List (Nat × Nat) → SqlWalState
  | [] => st
  | (w0, w1) :: rest => sqlWalChecksum (sqlWalStep st w0 w1) rest

/-- Incremental chaining theorem: computing WAL checksum over concatenated chunks (e.g. 4× unrolled
blocks + scalar tail, or multi-frame WAL logs) equals sequential 1-pair-at-a-time computation. -/
theorem sqlWalChecksum_append (st : SqlWalState) (xs ys : List (Nat × Nat)) :
    sqlWalChecksum st (xs ++ ys) = sqlWalChecksum (sqlWalChecksum st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨w0, w1⟩
      simp only [List.cons_append, sqlWalChecksum]
      exact ih (sqlWalStep st w0 w1)

/-- Single-word corruption sensitivity: altering `w0` modulo `2^32` (including any 1-bit flip)
ALWAYS changes `s0'` (and therefore the resulting `SqlWalState`). -/
theorem sqlWalStep_w0_flip_changes_state (st : SqlWalState) (w0 w0' w1 : Nat)
    (hDiff : w0' % walMod32 ≠ w0 % walMod32) :
    sqlWalStep st w0' w1 ≠ sqlWalStep st w0 w1 := by
  intro hEq
  have hs0 : (st.s0 + w0' + st.s1) % walMod32 = (st.s0 + w0 + st.s1) % walMod32 :=
    congrArg SqlWalState.s0 hEq
  unfold walMod32 at hs0 hDiff
  omega

/-- Single-word corruption sensitivity: altering `w1` modulo `2^32` (including any 1-bit flip)
ALWAYS changes `s1'` (and therefore the resulting `SqlWalState`). -/
theorem sqlWalStep_w1_flip_changes_state (st : SqlWalState) (w0 w1 w1' : Nat)
    (hDiff : w1' % walMod32 ≠ w1 % walMod32) :
    sqlWalStep st w0 w1' ≠ sqlWalStep st w0 w1 := by
  intro hEq
  have hs1 : (st.s1 + w1' + (st.s0 + w0 + st.s1) % walMod32) % walMod32 =
      (st.s1 + w1 + (st.s0 + w0 + st.s1) % walMod32) % walMod32 :=
    congrArg SqlWalState.s1 hEq
  unfold walMod32 at hs1 hDiff
  omega

/-- A WAL log frame carrying payload word pairs and its recorded cumulative checksum. -/
structure SqlWalFrame where
  words : List (Nat × Nat)
  recorded : SqlWalState
  deriving DecidableEq, Repr

/-- Crash-safe fail-closed WAL prefix recovery: replays frames in order, stopping immediately
at the first frame whose recomputed cumulative checksum disagrees with `frame.recorded`.
Returns the count of validated prefix frames and the final verified checksum state. -/
def walReplay (st : SqlWalState) : List SqlWalFrame → Nat × SqlWalState
  | [] => (0, st)
  | f :: rest =>
      let st' := sqlWalChecksum st f.words
      if st' == f.recorded then
        let (n, stFinal) := walReplay st' rest
        (n + 1, stFinal)
      else
        (0, st)

/-- Fail-closed crash recovery theorem: if a frame's final word pair `(w0, w1)` suffers ANY
single-word corruption (`w0' % 2^32 ≠ w0 % 2^32`), `walReplay` rejects the corrupt frame
immediately (applying `0` frames from the corruption point onward) and preserves the exact
last valid pre-corruption state `st`. -/
theorem walReplay_rejects_corrupt_frame
    (st : SqlWalState) (prefixWords : List (Nat × Nat))
    (w0 w0' w1 : Nat) (tailFrames : List SqlWalFrame)
    (hDiff : w0' % walMod32 ≠ w0 % walMod32) :
    let validChecksum := sqlWalChecksum st (prefixWords ++ [(w0, w1)])
    let corruptFrame : SqlWalFrame :=
      { words := prefixWords ++ [(w0', w1)], recorded := validChecksum }
    walReplay st (corruptFrame :: tailFrames) = (0, st) := by
  dsimp only
  unfold walReplay
  have hNe : sqlWalChecksum st (prefixWords ++ [(w0', w1)]) ≠
      sqlWalChecksum st (prefixWords ++ [(w0, w1)]) := by
    rw [sqlWalChecksum_append, sqlWalChecksum_append]
    simp only [sqlWalChecksum]
    exact sqlWalStep_w0_flip_changes_state (sqlWalChecksum st prefixWords) w0 w0' w1 hDiff
  have hBeq : (sqlWalChecksum st (prefixWords ++ [(w0', w1)]) ==
      sqlWalChecksum st (prefixWords ++ [(w0, w1)])) = false := beq_false_of_ne hNe
  simp [hBeq]

-- ============================================================================
-- PART 4: AVX-512 8-Wide & 32-Wide Masked `WHERE lo <= x <= hi` Equivalence
-- ============================================================================

/-- Exact scalar specification of `WHERE lo <= x <= hi` returning `(count, sum)`. -/
def sqlFilterAggScalar (lo hi : Int) : List Int → Nat × Int
  | [] => (0, 0)
  | x :: rest =>
      let (c, s) := sqlFilterAggScalar lo hi rest
      if lo ≤ x ∧ x ≤ hi then (c + 1, s + x) else (c, s)

/-- Accumulator-passing scalar tail helper (mirrors the scalar tail loop of `sql_filter_sum_avx512`). -/
def sqlFilterAggAcc (lo hi : Int) (acc : Nat × Int) : List Int → Nat × Int
  | [] => acc
  | x :: rest =>
      let acc' := if lo ≤ x ∧ x ≤ hi then (acc.1 + 1, acc.2 + x) else acc
      sqlFilterAggAcc lo hi acc' rest

/-- Single 8-lane AVX-512F masked `vpcmpq` + `vpaddq` + `vpsubq` step over 8 `Int` lanes. -/
def sqlFilterLane8 (lo hi : Int) (acc : Nat × Int)
    (x0 x1 x2 x3 x4 x5 x6 x7 : Int) : Nat × Int :=
  let step (a : Nat × Int) (x : Int) : Nat × Int :=
    if lo ≤ x ∧ x ≤ hi then (a.1 + 1, a.2 + x) else a
  step (step (step (step (step (step (step (step acc x0) x1) x2) x3) x4) x5) x6) x7

/-- 8-wide tail loop mirroring `.Ltail8` of `sql_filter_sum_avx512`. -/
def sqlFilterTail8 (lo hi : Int) (acc : Nat × Int) : List Int → Nat × Int
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: rest =>
      sqlFilterTail8 lo hi (sqlFilterLane8 lo hi acc x0 x1 x2 x3 x4 x5 x6 x7) rest
  | tail => sqlFilterAggAcc lo hi acc tail

/-- 4×8 = 32-wide unrolled AVX-512F loop with 4 independent `(count, sum)` accumulators
mirroring `.Lloop32` + 4-way horizontal merge + `.Ltail8` + `.Lscalar` of `sql_filter_sum_avx512`. -/
def sqlFilterLoop32 (lo hi : Int) (a0 a1 a2 a3 : Nat × Int) : List Int → Nat × Int
  | x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 ::
    x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 ::
    x16 :: x17 :: x18 :: x19 :: x20 :: x21 :: x22 :: x23 ::
    x24 :: x25 :: x26 :: x27 :: x28 :: x29 :: x30 :: x31 :: rest =>
      let a0' := sqlFilterLane8 lo hi a0 x0 x1 x2 x3 x4 x5 x6 x7
      let a1' := sqlFilterLane8 lo hi a1 x8 x9 x10 x11 x12 x13 x14 x15
      let a2' := sqlFilterLane8 lo hi a2 x16 x17 x18 x19 x20 x21 x22 x23
      let a3' := sqlFilterLane8 lo hi a3 x24 x25 x26 x27 x28 x29 x30 x31
      sqlFilterLoop32 lo hi a0' a1' a2' a3' rest
  | rem =>
      let merged : Nat × Int :=
        (a0.1 + a1.1 + a2.1 + a3.1, a0.2 + a1.2 + a2.2 + a3.2)
      sqlFilterTail8 lo hi merged rem

/-- Complete top-level functional model of `sql_filter_sum_avx512` (including empty-range fast path
`lo > hi`, 4×8 unrolled 32-lane vector loop, 8-lane tail, and scalar tail). -/
def sqlFilterAggAvx512Model (lo hi : Int) (xs : List Int) : Nat × Int :=
  if hi < lo then (0, 0)
  else sqlFilterLoop32 lo hi (0, 0) (0, 0) (0, 0) (0, 0) xs

private theorem sqlFilterAggAcc_eq (lo hi : Int) (acc : Nat × Int) (xs : List Int) :
    sqlFilterAggAcc lo hi acc xs =
      (acc.1 + (sqlFilterAggScalar lo hi xs).1, acc.2 + (sqlFilterAggScalar lo hi xs).2) := by
  induction xs generalizing acc with
  | nil => simp [sqlFilterAggAcc, sqlFilterAggScalar]
  | cons x rest ih =>
      simp only [sqlFilterAggAcc, sqlFilterAggScalar]
      split
      · rw [ih]
        apply Prod.ext <;> dsimp only <;> omega
      · rw [ih]

private theorem sqlFilterLane8_eq (lo hi : Int) (acc : Nat × Int)
    (x0 x1 x2 x3 x4 x5 x6 x7 : Int) :
    sqlFilterLane8 lo hi acc x0 x1 x2 x3 x4 x5 x6 x7 =
      sqlFilterAggAcc lo hi acc [x0, x1, x2, x3, x4, x5, x6, x7] := by
  rfl

private theorem sqlFilterAggAcc_append (lo hi : Int) (acc : Nat × Int) (xs ys : List Int) :
    sqlFilterAggAcc lo hi acc (xs ++ ys) =
      sqlFilterAggAcc lo hi (sqlFilterAggAcc lo hi acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.cons_append, sqlFilterAggAcc]
      exact ih _

private theorem sqlFilterTail8_eq (lo hi : Int) (acc : Nat × Int) (xs : List Int) :
    sqlFilterTail8 lo hi acc xs = sqlFilterAggAcc lo hi acc xs := by
  induction acc, xs using sqlFilterTail8.induct lo hi with
  | case1 acc x0 x1 x2 x3 x4 x5 x6 x7 rest ih =>
      unfold sqlFilterTail8
      rw [ih, sqlFilterLane8_eq]
      rfl
  | case2 acc tail h1 =>
      unfold sqlFilterTail8
      split
      · exfalso; exact h1 _ _ _ _ _ _ _ _ _ rfl
      · rfl

private theorem sqlFilterAggScalar_append (lo hi : Int) (xs ys : List Int) :
    sqlFilterAggScalar lo hi (xs ++ ys) =
      ((sqlFilterAggScalar lo hi xs).1 + (sqlFilterAggScalar lo hi ys).1,
       (sqlFilterAggScalar lo hi xs).2 + (sqlFilterAggScalar lo hi ys).2) := by
  induction xs with
  | nil => simp [sqlFilterAggScalar]
  | cons x rest ih =>
      simp only [List.cons_append, sqlFilterAggScalar]
      rw [ih]
      split <;> apply Prod.ext <;> dsimp only <;> omega

private theorem sqlFilterLoop32_eq (lo hi : Int) (a0 a1 a2 a3 : Nat × Int) (xs : List Int) :
    sqlFilterLoop32 lo hi a0 a1 a2 a3 xs =
      (a0.1 + a1.1 + a2.1 + a3.1 + (sqlFilterAggScalar lo hi xs).1,
       a0.2 + a1.2 + a2.2 + a3.2 + (sqlFilterAggScalar lo hi xs).2) := by
  unfold sqlFilterLoop32
  split
  · rename_i x0 x1 x2 x3 x4 x5 x6 x7
      x8 x9 x10 x11 x12 x13 x14 x15
      x16 x17 x18 x19 x20 x21 x22 x23
      x24 x25 x26 x27 x28 x29 x30 x31 rest
    rw [sqlFilterLoop32_eq lo hi _ _ _ _ rest]
    rw [sqlFilterLane8_eq, sqlFilterLane8_eq, sqlFilterLane8_eq, sqlFilterLane8_eq]
    rw [sqlFilterAggAcc_eq, sqlFilterAggAcc_eq, sqlFilterAggAcc_eq, sqlFilterAggAcc_eq]
    have hList :
        (x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 ::
         x8 :: x9 :: x10 :: x11 :: x12 :: x13 :: x14 :: x15 ::
         x16 :: x17 :: x18 :: x19 :: x20 :: x21 :: x22 :: x23 ::
         x24 :: x25 :: x26 :: x27 :: x28 :: x29 :: x30 :: x31 :: rest) =
        [x0, x1, x2, x3, x4, x5, x6, x7] ++
        ([x8, x9, x10, x11, x12, x13, x14, x15] ++
         ([x16, x17, x18, x19, x20, x21, x22, x23] ++
          ([x24, x25, x26, x27, x28, x29, x30, x31] ++ rest))) := rfl
    rw [hList, sqlFilterAggScalar_append, sqlFilterAggScalar_append,
        sqlFilterAggScalar_append, sqlFilterAggScalar_append]
    apply Prod.ext <;> dsimp only <;> omega
  · rw [sqlFilterTail8_eq, sqlFilterAggAcc_eq]
termination_by xs.length

private theorem sqlFilterAggScalar_empty_range (lo hi : Int) (hEmpty : hi < lo) (xs : List Int) :
    sqlFilterAggScalar lo hi xs = (0, 0) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [sqlFilterAggScalar, ih]
      have hFalse : ¬ (lo ≤ x ∧ x ≤ hi) := by omega
      simp [hFalse]

/-- Master universal equivalence theorem for AVX-512 columnar `WHERE lo <= x <= hi` `(COUNT, SUM)`:
holds for ALL column lengths `n : Nat`, ALL `lo, hi : Int`, and ALL integer columns `xs`! -/
theorem sqlFilterAgg_avx512_equiv_scalar (lo hi : Int) (xs : List Int) :
    sqlFilterAggAvx512Model lo hi xs = sqlFilterAggScalar lo hi xs := by
  unfold sqlFilterAggAvx512Model
  by_cases hEmpty : hi < lo
  · simp only [hEmpty, ↓reduceIte]
    exact (sqlFilterAggScalar_empty_range lo hi hEmpty xs).symm
  · simp only [hEmpty, ↓reduceIte]
    rw [sqlFilterLoop32_eq]
    apply Prod.ext <;> dsimp only <;> omega

-- ============================================================================
-- PART 5: Verbatim x86-64 / VEX / EVEX Machine Bytes & Structural Decode Proof
-- ============================================================================

-- Kernel 1: `sql_filter_sum_avx512` (498 bytes, 8 segments of <= 64 B)
def sqlFilterSumAvx512Bytes_seg0 : List UInt8 := [
  0x31, 0xC0, 0x45, 0x31, 0xD2, 0x48, 0x85, 0xF6, 0x0F, 0x84, 0xDC, 0x01, 0x00, 0x00, 0x48, 0x39,
  0xCA, 0x0F, 0x8F, 0xD3, 0x01, 0x00, 0x00, 0x48, 0x83, 0xFE, 0x08, 0x0F, 0x82, 0x9F, 0x01, 0x00,
  0x00, 0x62, 0xF2, 0xFD, 0x48, 0x7C, 0xC2, 0x62, 0xF2, 0xFD, 0x48, 0x7C, 0xC9, 0x62, 0x53, 0xAD,
  0x48, 0x25, 0xD2, 0xFF, 0x62, 0xF1, 0xED, 0x48, 0xEF, 0xD2, 0x62, 0xF1, 0xE5, 0x48, 0xEF, 0xDB
]

def sqlFilterSumAvx512Bytes_seg1 : List UInt8 := [
  0x62, 0xF1, 0xDD, 0x48, 0xEF, 0xE4, 0x62, 0xF1, 0xD5, 0x48, 0xEF, 0xED, 0x62, 0x51, 0xA5, 0x48,
  0xEF, 0xDB, 0x62, 0x51, 0x9D, 0x48, 0xEF, 0xE4, 0x62, 0x51, 0x95, 0x48, 0xEF, 0xED, 0x62, 0x51,
  0x8D, 0x48, 0xEF, 0xF6, 0x48, 0x83, 0xFE, 0x20, 0x0F, 0x82, 0xBC, 0x00, 0x00, 0x00, 0x62, 0xF1,
  0xFE, 0x48, 0x6F, 0x37, 0x62, 0xF1, 0xFE, 0x48, 0x6F, 0x7F, 0x01, 0x62, 0x71, 0xFE, 0x48, 0x6F
]

def sqlFilterSumAvx512Bytes_seg2 : List UInt8 := [
  0x47, 0x02, 0x62, 0x71, 0xFE, 0x48, 0x6F, 0x4F, 0x03, 0x62, 0xF3, 0xFD, 0x48, 0x1F, 0xCE, 0x02,
  0x62, 0xF3, 0xFD, 0x48, 0x1F, 0xD7, 0x02, 0x62, 0xD3, 0xFD, 0x48, 0x1F, 0xD8, 0x02, 0x62, 0xD3,
  0xFD, 0x48, 0x1F, 0xE1, 0x02, 0x62, 0xF3, 0xCD, 0x49, 0x1F, 0xC9, 0x02, 0x62, 0xF3, 0xC5, 0x4A,
  0x1F, 0xD1, 0x02, 0x62, 0xF3, 0xBD, 0x4B, 0x1F, 0xD9, 0x02, 0x62, 0xF3, 0xB5, 0x4C, 0x1F, 0xE1
]

def sqlFilterSumAvx512Bytes_seg3 : List UInt8 := [
  0x02, 0x62, 0xF1, 0xED, 0x49, 0xD4, 0xD6, 0x62, 0xF1, 0xE5, 0x4A, 0xD4, 0xDF, 0x62, 0xD1, 0xDD,
  0x4B, 0xD4, 0xE0, 0x62, 0xD1, 0xD5, 0x4C, 0xD4, 0xE9, 0x62, 0x51, 0xA5, 0x49, 0xFB, 0xDA, 0x62,
  0x51, 0x9D, 0x4A, 0xFB, 0xE2, 0x62, 0x51, 0x95, 0x4B, 0xFB, 0xEA, 0x62, 0x51, 0x8D, 0x4C, 0xFB,
  0xF2, 0x48, 0x81, 0xC7, 0x00, 0x01, 0x00, 0x00, 0x48, 0x83, 0xEE, 0x20, 0x48, 0x83, 0xFE, 0x20
]

def sqlFilterSumAvx512Bytes_seg4 : List UInt8 := [
  0x0F, 0x83, 0x68, 0xFF, 0xFF, 0xFF, 0x62, 0xF1, 0xED, 0x48, 0xD4, 0xD3, 0x62, 0xF1, 0xDD, 0x48,
  0xD4, 0xE5, 0x62, 0xF1, 0xED, 0x48, 0xD4, 0xD4, 0x62, 0x51, 0xA5, 0x48, 0xD4, 0xDC, 0x62, 0x51,
  0x95, 0x48, 0xD4, 0xEE, 0x62, 0x51, 0xA5, 0x48, 0xD4, 0xDD, 0x48, 0x83, 0xFE, 0x08, 0x0F, 0x82,
  0x32, 0x00, 0x00, 0x00, 0x62, 0xF1, 0xFE, 0x48, 0x6F, 0x37, 0x62, 0xF3, 0xFD, 0x48, 0x1F, 0xCE
]

def sqlFilterSumAvx512Bytes_seg5 : List UInt8 := [
  0x02, 0x62, 0xF3, 0xCD, 0x49, 0x1F, 0xC9, 0x02, 0x62, 0xF1, 0xED, 0x49, 0xD4, 0xD6, 0x62, 0x51,
  0xA5, 0x49, 0xFB, 0xDA, 0x48, 0x83, 0xC7, 0x40, 0x48, 0x83, 0xEE, 0x08, 0x48, 0x83, 0xFE, 0x08,
  0x0F, 0x83, 0xCE, 0xFF, 0xFF, 0xFF, 0x62, 0xF3, 0xFD, 0x48, 0x3B, 0xD6, 0x01, 0xC4, 0xE1, 0x6D,
  0xD4, 0xD6, 0xC4, 0xE3, 0x7D, 0x39, 0xD6, 0x01, 0xC4, 0xE1, 0x69, 0xD4, 0xD6, 0xC4, 0xE1, 0x79
]

def sqlFilterSumAvx512Bytes_seg6 : List UInt8 := [
  0x70, 0xF2, 0xEE, 0xC4, 0xE1, 0x69, 0xD4, 0xD6, 0xC4, 0xC1, 0xF9, 0x7E, 0xD2, 0x62, 0x73, 0xFD,
  0x48, 0x3B, 0xDF, 0x01, 0xC4, 0x61, 0x25, 0xD4, 0xDF, 0xC4, 0x63, 0x7D, 0x39, 0xDF, 0x01, 0xC4,
  0x61, 0x21, 0xD4, 0xDF, 0xC4, 0xC1, 0x79, 0x70, 0xFB, 0xEE, 0xC4, 0x61, 0x21, 0xD4, 0xDF, 0xC4,
  0x61, 0xF9, 0x7E, 0xD8, 0xC5, 0xF8, 0x77, 0x48, 0x85, 0xF6, 0x0F, 0x84, 0x2A, 0x00, 0x00, 0x00
]

def sqlFilterSumAvx512Bytes_seg7 : List UInt8 := [
  0x4C, 0x8B, 0x1F, 0x49, 0x39, 0xD3, 0x0F, 0x8C, 0x10, 0x00, 0x00, 0x00, 0x49, 0x39, 0xCB, 0x0F,
  0x8F, 0x07, 0x00, 0x00, 0x00, 0x48, 0x83, 0xC0, 0x01, 0x4D, 0x01, 0xDA, 0x48, 0x83, 0xC7, 0x08,
  0x48, 0x83, 0xEE, 0x01, 0x0F, 0x85, 0xD6, 0xFF, 0xFF, 0xFF, 0x49, 0x89, 0x00, 0x4D, 0x89, 0x50,
  0x08, 0xC3
]

def sqlFilterSumAvx512Bytes : List UInt8 :=
  sqlFilterSumAvx512Bytes_seg0 ++ sqlFilterSumAvx512Bytes_seg1 ++
  sqlFilterSumAvx512Bytes_seg2 ++ sqlFilterSumAvx512Bytes_seg3 ++
  sqlFilterSumAvx512Bytes_seg4 ++ sqlFilterSumAvx512Bytes_seg5 ++
  sqlFilterSumAvx512Bytes_seg6 ++ sqlFilterSumAvx512Bytes_seg7

def sqlFilterByte (i : Nat) : Option UInt8 :=
  match i / 64 with
  | 0 => sqlFilterSumAvx512Bytes_seg0[i % 64]?
  | 1 => sqlFilterSumAvx512Bytes_seg1[i % 64]?
  | 2 => sqlFilterSumAvx512Bytes_seg2[i % 64]?
  | 3 => sqlFilterSumAvx512Bytes_seg3[i % 64]?
  | 4 => sqlFilterSumAvx512Bytes_seg4[i % 64]?
  | 5 => sqlFilterSumAvx512Bytes_seg5[i % 64]?
  | 6 => sqlFilterSumAvx512Bytes_seg6[i % 64]?
  | 7 => sqlFilterSumAvx512Bytes_seg7[i % 64]?
  | _ => none

-- Kernel 2: `sql_btree_bsearch_x86` (86 bytes, 2 segments of <= 64 B)
def sqlBtreeBsearchX86Bytes_seg0 : List UInt8 := [
  0x31, 0xC0, 0x48, 0x89, 0xF1, 0x48, 0x85, 0xC9, 0x0F, 0x84, 0x44, 0x00, 0x00, 0x00, 0x49, 0x89,
  0xC8, 0x49, 0x29, 0xC0, 0x49, 0xC1, 0xE8, 0x01, 0x49, 0x01, 0xC0, 0x4E, 0x8B, 0x0C, 0xC7, 0x4D,
  0x8D, 0x50, 0x01, 0x49, 0x39, 0xD1, 0x49, 0x0F, 0x4C, 0xC2, 0x49, 0x0F, 0x4D, 0xC8, 0x48, 0x39,
  0xC8, 0x0F, 0x82, 0xD7, 0xFF, 0xFF, 0xFF, 0x48, 0x39, 0xF0, 0x0F, 0x83, 0x12, 0x00, 0x00, 0x00
]

def sqlBtreeBsearchX86Bytes_seg1 : List UInt8 := [
  0x4C, 0x8B, 0x0C, 0xC7, 0x49, 0x89, 0xC2, 0x49, 0xF7, 0xD2, 0x49, 0x39, 0xD1, 0x49, 0x0F, 0x45,
  0xC2, 0xC3, 0x48, 0xF7, 0xD0, 0xC3
]

def sqlBtreeBsearchX86Bytes : List UInt8 :=
  sqlBtreeBsearchX86Bytes_seg0 ++ sqlBtreeBsearchX86Bytes_seg1

def sqlBtreeByte (i : Nat) : Option UInt8 :=
  match i / 64 with
  | 0 => sqlBtreeBsearchX86Bytes_seg0[i % 64]?
  | 1 => sqlBtreeBsearchX86Bytes_seg1[i % 64]?
  | _ => none

-- Kernel 3: `sql_varint_batch_x86` (163 bytes, 3 segments of <= 64 B)
def sqlVarintBatchX86Bytes_seg0 : List UInt8 := [
  0x31, 0xC0, 0x45, 0x31, 0xC0, 0x48, 0x39, 0xC8, 0x0F, 0x83, 0x94, 0x00, 0x00, 0x00, 0x49, 0x39,
  0xF0, 0x0F, 0x83, 0x8B, 0x00, 0x00, 0x00, 0x46, 0x0F, 0xB6, 0x0C, 0x07, 0x41, 0xF7, 0xC1, 0x80,
  0x00, 0x00, 0x00, 0x0F, 0x85, 0x11, 0x00, 0x00, 0x00, 0x4C, 0x89, 0x0C, 0xC2, 0x49, 0x83, 0xC0,
  0x01, 0x48, 0x83, 0xC0, 0x01, 0xE9, 0xCB, 0xFF, 0xFF, 0xFF, 0x41, 0x83, 0xE1, 0x7F, 0x49, 0x83
]

def sqlVarintBatchX86Bytes_seg1 : List UInt8 := [
  0xC0, 0x01, 0x41, 0xBA, 0x07, 0x00, 0x00, 0x00, 0x49, 0x39, 0xF0, 0x0F, 0x83, 0x51, 0x00, 0x00,
  0x00, 0x46, 0x0F, 0xB6, 0x1C, 0x07, 0x49, 0x83, 0xC0, 0x01, 0x49, 0xC1, 0xE1, 0x07, 0x41, 0xF7,
  0xC3, 0x80, 0x00, 0x00, 0x00, 0x0F, 0x84, 0x27, 0x00, 0x00, 0x00, 0x41, 0x83, 0xE3, 0x7F, 0x4D,
  0x09, 0xD9, 0x49, 0x83, 0xEA, 0x01, 0x0F, 0x85, 0xCC, 0xFF, 0xFF, 0xFF, 0x49, 0x39, 0xF0, 0x0F
]

def sqlVarintBatchX86Bytes_seg2 : List UInt8 := [
  0x83, 0x1D, 0x00, 0x00, 0x00, 0x46, 0x0F, 0xB6, 0x1C, 0x07, 0x49, 0x83, 0xC0, 0x01, 0x49, 0xC1,
  0xE1, 0x08, 0x4D, 0x09, 0xD9, 0x4C, 0x89, 0x0C, 0xC2, 0x48, 0x83, 0xC0, 0x01, 0xE9, 0x63, 0xFF,
  0xFF, 0xFF, 0xC3
]

def sqlVarintBatchX86Bytes : List UInt8 :=
  sqlVarintBatchX86Bytes_seg0 ++ sqlVarintBatchX86Bytes_seg1 ++ sqlVarintBatchX86Bytes_seg2

def sqlVarintByte (i : Nat) : Option UInt8 :=
  match i / 64 with
  | 0 => sqlVarintBatchX86Bytes_seg0[i % 64]?
  | 1 => sqlVarintBatchX86Bytes_seg1[i % 64]?
  | 2 => sqlVarintBatchX86Bytes_seg2[i % 64]?
  | _ => none

-- Kernel 4: `sql_wal_checksum_x86` (150 bytes, 3 segments of <= 64 B)
def sqlWalChecksumX86Bytes_seg0 : List UInt8 := [
  0x89, 0xD2, 0x89, 0xC9, 0x48, 0x83, 0xFE, 0x04, 0x0F, 0x82, 0x51, 0x00, 0x00, 0x00, 0x03, 0x17,
  0x44, 0x8B, 0x4F, 0x04, 0x41, 0x01, 0xC9, 0x01, 0xCA, 0x41, 0x8D, 0x0C, 0x11, 0x03, 0x57, 0x08,
  0x44, 0x8B, 0x4F, 0x0C, 0x41, 0x01, 0xC9, 0x01, 0xCA, 0x41, 0x8D, 0x0C, 0x11, 0x03, 0x57, 0x10,
  0x44, 0x8B, 0x4F, 0x14, 0x41, 0x01, 0xC9, 0x01, 0xCA, 0x41, 0x8D, 0x0C, 0x11, 0x03, 0x57, 0x18
]

def sqlWalChecksumX86Bytes_seg1 : List UInt8 := [
  0x44, 0x8B, 0x4F, 0x1C, 0x41, 0x01, 0xC9, 0x01, 0xCA, 0x41, 0x8D, 0x0C, 0x11, 0x48, 0x83, 0xC7,
  0x20, 0x48, 0x83, 0xEE, 0x04, 0x48, 0x83, 0xFE, 0x04, 0x0F, 0x83, 0xAF, 0xFF, 0xFF, 0xFF, 0x48,
  0x85, 0xF6, 0x0F, 0x84, 0x1D, 0x00, 0x00, 0x00, 0x03, 0x17, 0x44, 0x8B, 0x4F, 0x04, 0x41, 0x01,
  0xC9, 0x01, 0xCA, 0x41, 0x8D, 0x0C, 0x11, 0x48, 0x83, 0xC7, 0x08, 0x48, 0x83, 0xEE, 0x01, 0x0F
]

def sqlWalChecksumX86Bytes_seg2 : List UInt8 := [
  0x85, 0xE3, 0xFF, 0xFF, 0xFF, 0x41, 0x89, 0x10, 0x41, 0x89, 0x48, 0x04, 0x89, 0xC8, 0x48, 0xC1,
  0xE0, 0x20, 0x48, 0x09, 0xD0, 0xC3
]

def sqlWalChecksumX86Bytes : List UInt8 :=
  sqlWalChecksumX86Bytes_seg0 ++ sqlWalChecksumX86Bytes_seg1 ++ sqlWalChecksumX86Bytes_seg2

def sqlWalByte (i : Nat) : Option UInt8 :=
  match i / 64 with
  | 0 => sqlWalChecksumX86Bytes_seg0[i % 64]?
  | 1 => sqlWalChecksumX86Bytes_seg1[i % 64]?
  | 2 => sqlWalChecksumX86Bytes_seg2[i % 64]?
  | _ => none

-- Segment-lookup equivalence helpers (shallow for 8 MiB `nanoda_bin`)
private theorem list_getElem?_append_64 {a b : List UInt8} (ha : a.length = 64) (i : Nat) :
    (a ++ b)[i]? = if i < 64 then a[i]? else b[i - 64]? := by
  by_cases h : i < 64
  · simp only [h, ↓reduceIte]
    exact List.getElem?_append_left (by omega)
  · simp only [h, ↓reduceIte]
    rw [List.getElem?_append_right (by omega), ha]

private theorem sqlFilterByte_eq (i : Nat) : sqlFilterSumAvx512Bytes[i]? = sqlFilterByte i := by
  unfold sqlFilterSumAvx512Bytes sqlFilterByte
  have h0 : sqlFilterSumAvx512Bytes_seg0.length = 64 := rfl
  have h1 : sqlFilterSumAvx512Bytes_seg1.length = 64 := rfl
  have h2 : sqlFilterSumAvx512Bytes_seg2.length = 64 := rfl
  have h3 : sqlFilterSumAvx512Bytes_seg3.length = 64 := rfl
  have h4 : sqlFilterSumAvx512Bytes_seg4.length = 64 := rfl
  have h5 : sqlFilterSumAvx512Bytes_seg5.length = 64 := rfl
  have h6 : sqlFilterSumAvx512Bytes_seg6.length = 64 := rfl
  have h7 : sqlFilterSumAvx512Bytes_seg7.length = 50 := rfl
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc,
      List.append_assoc, List.append_assoc]
  rw [list_getElem?_append_64 h0]
  by_cases c0 : i < 64
  · simp [c0, Nat.div_eq_of_lt c0, Nat.mod_eq_of_lt c0]
  · simp only [c0, ↓reduceIte]; rw [list_getElem?_append_64 h1]
    by_cases c1 : i - 64 < 64
    · have hd : i / 64 = 1 := by omega
      have hm : i % 64 = i - 64 := by omega
      simp [c1, hd, hm]
    · simp only [c1, ↓reduceIte]; rw [list_getElem?_append_64 h2]
      by_cases c2 : i - 64 - 64 < 64
      · have hd : i / 64 = 2 := by omega
        have hm : i % 64 = i - 64 - 64 := by omega
        simp [c2, hd, hm]
      · simp only [c2, ↓reduceIte]; rw [list_getElem?_append_64 h3]
        by_cases c3 : i - 64 - 64 - 64 < 64
        · have hd : i / 64 = 3 := by omega
          have hm : i % 64 = i - 64 - 64 - 64 := by omega
          simp [c3, hd, hm]
        · simp only [c3, ↓reduceIte]; rw [list_getElem?_append_64 h4]
          by_cases c4 : i - 64 - 64 - 64 - 64 < 64
          · have hd : i / 64 = 4 := by omega
            have hm : i % 64 = i - 64 - 64 - 64 - 64 := by omega
            simp [c4, hd, hm]
          · simp only [c4, ↓reduceIte]; rw [list_getElem?_append_64 h5]
            by_cases c5 : i - 64 - 64 - 64 - 64 - 64 < 64
            · have hd : i / 64 = 5 := by omega
              have hm : i % 64 = i - 64 - 64 - 64 - 64 - 64 := by omega
              simp [c5, hd, hm]
            · simp only [c5, ↓reduceIte]; rw [list_getElem?_append_64 h6]
              by_cases c6 : i - 64 - 64 - 64 - 64 - 64 - 64 < 64
              · have hd : i / 64 = 6 := by omega
                have hm : i % 64 = i - 64 - 64 - 64 - 64 - 64 - 64 := by omega
                simp [c6, hd, hm]
              · simp only [c6, ↓reduceIte]
                by_cases c7 : i < 512
                · have hd : i / 64 = 7 := by omega
                  have hm : i % 64 = i - 64 - 64 - 64 - 64 - 64 - 64 - 64 := by omega
                  simp [hd, hm]
                · have hge : 50 ≤ i - 64 - 64 - 64 - 64 - 64 - 64 - 64 := by omega
                  have hNone : sqlFilterSumAvx512Bytes_seg7[i - 64 - 64 - 64 - 64 - 64 - 64 - 64]? = none :=
                    List.getElem?_eq_none (by omega)
                  rw [hNone]
                  have hd : 8 ≤ i / 64 := by omega
                  cases hq : i / 64 with
                  | zero => omega
                  | succ n1 => cases n1 with
                    | zero => omega
                    | succ n2 => cases n2 with
                      | zero => omega
                      | succ n3 => cases n3 with
                        | zero => omega
                        | succ n4 => cases n4 with
                          | zero => omega
                          | succ n5 => cases n5 with
                            | zero => omega
                            | succ n6 => cases n6 with
                              | zero => omega
                              | succ n7 => cases n7 with
                                | zero => omega
                                | succ _ => rfl

private theorem sqlBtreeByte_eq (i : Nat) : sqlBtreeBsearchX86Bytes[i]? = sqlBtreeByte i := by
  unfold sqlBtreeBsearchX86Bytes sqlBtreeByte
  have h0 : sqlBtreeBsearchX86Bytes_seg0.length = 64 := rfl
  have h1 : sqlBtreeBsearchX86Bytes_seg1.length = 22 := rfl
  rw [list_getElem?_append_64 h0]
  by_cases c0 : i < 64
  · simp [c0, Nat.div_eq_of_lt c0, Nat.mod_eq_of_lt c0]
  · simp only [c0, ↓reduceIte]
    by_cases c1 : i < 128
    · have hd : i / 64 = 1 := by omega
      have hm : i % 64 = i - 64 := by omega
      simp [hd, hm]
    · have hNone : sqlBtreeBsearchX86Bytes_seg1[i - 64]? = none := List.getElem?_eq_none (by omega)
      rw [hNone]
      have hd : 2 ≤ i / 64 := by omega
      cases hq : i / 64 with
      | zero => omega
      | succ n1 => cases n1 with
        | zero => omega
        | succ _ => rfl

private theorem sqlVarintByte_eq (i : Nat) : sqlVarintBatchX86Bytes[i]? = sqlVarintByte i := by
  unfold sqlVarintBatchX86Bytes sqlVarintByte
  have h0 : sqlVarintBatchX86Bytes_seg0.length = 64 := rfl
  have h1 : sqlVarintBatchX86Bytes_seg1.length = 64 := rfl
  have h2 : sqlVarintBatchX86Bytes_seg2.length = 35 := rfl
  rw [List.append_assoc, list_getElem?_append_64 h0]
  by_cases c0 : i < 64
  · simp [c0, Nat.div_eq_of_lt c0, Nat.mod_eq_of_lt c0]
  · simp only [c0, ↓reduceIte]; rw [list_getElem?_append_64 h1]
    by_cases c1 : i - 64 < 64
    · have hd : i / 64 = 1 := by omega
      have hm : i % 64 = i - 64 := by omega
      simp [c1, hd, hm]
    · simp only [c1, ↓reduceIte]
      by_cases c2 : i < 192
      · have hd : i / 64 = 2 := by omega
        have hm : i % 64 = i - 64 - 64 := by omega
        simp [hd, hm]
      · have hNone : sqlVarintBatchX86Bytes_seg2[i - 64 - 64]? = none :=
          List.getElem?_eq_none (by omega)
        rw [hNone]
        have hd : 3 ≤ i / 64 := by omega
        cases hq : i / 64 with
        | zero => omega
        | succ n1 => cases n1 with
          | zero => omega
          | succ n2 => cases n2 with
            | zero => omega
            | succ _ => rfl

private theorem sqlWalByte_eq (i : Nat) : sqlWalChecksumX86Bytes[i]? = sqlWalByte i := by
  unfold sqlWalChecksumX86Bytes sqlWalByte
  have h0 : sqlWalChecksumX86Bytes_seg0.length = 64 := rfl
  have h1 : sqlWalChecksumX86Bytes_seg1.length = 64 := rfl
  have h2 : sqlWalChecksumX86Bytes_seg2.length = 22 := rfl
  rw [List.append_assoc, list_getElem?_append_64 h0]
  by_cases c0 : i < 64
  · simp [c0, Nat.div_eq_of_lt c0, Nat.mod_eq_of_lt c0]
  · simp only [c0, ↓reduceIte]; rw [list_getElem?_append_64 h1]
    by_cases c1 : i - 64 < 64
    · have hd : i / 64 = 1 := by omega
      have hm : i % 64 = i - 64 := by omega
      simp [c1, hd, hm]
    · simp only [c1, ↓reduceIte]
      by_cases c2 : i < 192
      · have hd : i / 64 = 2 := by omega
        have hm : i % 64 = i - 64 - 64 := by omega
        simp [hd, hm]
      · have hNone : sqlWalChecksumX86Bytes_seg2[i - 64 - 64]? = none :=
          List.getElem?_eq_none (by omega)
        rw [hNone]
        have hd : 3 ≤ i / 64 := by omega
        cases hq : i / 64 with
        | zero => omega
        | succ n1 => cases n1 with
          | zero => omega
          | succ n2 => cases n2 with
            | zero => omega
            | succ _ => rfl

-- Strict caller-saved-only, non-privileged x86-64 + VEX + EVEX instruction decoder.

/-- Returns `true` iff GPR code `r ∈ {rax(0), rcx(1), rdx(2), rsi(6), rdi(7), r8(8), r9(9),
r10(10), r11(11)}`. Explicitly REJECTS `rbx(3)`, `rsp(4)`, `rbp(5)`, and `r12..r15(12..15)`! -/
def sqlIsCallerSavedGpr (r : Nat) : Bool :=
  r == 0 || r == 1 || r == 2 || r == 6 || r == 7 || r == 8 || r == 9 || r == 10 || r == 11

inductive SqlX86Class where
  | safeAluOrSimd
  | relBranch (target : Int)
  | retInsn
  deriving DecidableEq, Repr

structure SqlDecodedInsn where
  cls : SqlX86Class
  len : Nat
  deriving DecidableEq, Repr

def sqlReadLe32 (getB : Nat → Option UInt8) (pc : Nat) : Option Nat :=
  match getB pc, getB (pc + 1), getB (pc + 2), getB (pc + 3) with
  | some b0, some b1, some b2, some b3 =>
      some (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)
  | _, _, _, _ => none

def sqlSignExt32 (u : Nat) : Int :=
  if u < 2147483648 then (u : Int) else (u : Int) - 4294967296

/-- Validate ModRM + optional SIB + disp8/disp32 and enforce caller-saved-only GPR operands.
When `checkRegGpr = true`, `ModRM.reg` (with `rexR`) must be a caller-saved GPR; otherwise
`ModRM.reg` is an opcode extension (`checkRegGpr = false`). -/
def sqlCheckModrm (getB : Nat → Option UInt8) (pc : Nat)
    (rexR rexX rexB checkRegGpr : Bool) : Option Nat :=
  match getB pc with
  | none => none
  | some m =>
      let mn := m.toNat
      let modBits := mn / 64
      let regLow := (mn / 8) % 8
      let rmLow := mn % 8
      let fullReg := regLow + (if rexR then 8 else 0)
      if checkRegGpr && !sqlIsCallerSavedGpr fullReg then
        none
      else if modBits == 3 then
        let fullRm := rmLow + (if rexB then 8 else 0)
        if sqlIsCallerSavedGpr fullRm then some 1 else none
      else if rmLow == 4 then
        match getB (pc + 1) with
        | none => none
        | some sib =>
            let sn := sib.toNat
            let idxFull := ((sn / 8) % 8) + (if rexX then 8 else 0)
            let baseFull := (sn % 8) + (if rexB then 8 else 0)
            if !sqlIsCallerSavedGpr idxFull || !sqlIsCallerSavedGpr baseFull then
              none
            else if modBits == 0 then some 2
            else if modBits == 1 then
              match getB (pc + 2) with | some _ => some 3 | none => none
            else
              match sqlReadLe32 getB (pc + 2) with | some _ => some 6 | none => none
      else
        let baseFull := rmLow + (if rexB then 8 else 0)
        if !sqlIsCallerSavedGpr baseFull then
          none
        else if modBits == 0 then some 1
        else if modBits == 1 then
          match getB (pc + 1) with | some _ => some 2 | none => none
        else
          match sqlReadLe32 getB (pc + 1) with | some _ => some 5 | none => none

/-- Strict x86-64 + VEX + EVEX decoder for `NobleSQLite` native kernels.
Accepts ONLY verified non-privileged caller-saved-only instructions; rejects `syscall`, `hlt`,
`int`, `push`/`pop`, `call`, indirect jumps, and ANY reference to `rbx`/`rbp`/`rsp`/`r12..r15`. -/
def decodeSqlX86At (getB : Nat → Option UInt8) (pc : Nat) : Option SqlDecodedInsn :=
  match getB pc with
  | none => none
  | some b0 =>
      let n0 := b0.toNat
      -- 1. `ret` (`0xC3`)
      if n0 == 0xC3 then
        some { cls := .retInsn, len := 1 }
      -- 2. `vzeroupper` (`C5 F8 77`)
      else if n0 == 0xC5 then
        match getB (pc + 1), getB (pc + 2) with
        | some 0xF8, some 0x77 => some { cls := .safeAluOrSimd, len := 3 }
        | _, _ => none
      -- 3. 3-byte VEX (`0xC4`) AVX/AVX2 register-only reduction ops (`vpaddq`, `vextracti128`, `vpshufd`, `vmovq r64, xmm`)
      else if n0 == 0xC4 then
        match getB (pc + 1), getB (pc + 2), getB (pc + 3), getB (pc + 4) with
        | some v1, some _, some op, some modrm =>
            let mm := v1.toNat % 32
            let bExt := (v1.toNat / 32) % 2 == 0
            let modBits := modrm.toNat / 64
            let rmFull := (modrm.toNat % 8) + (if bExt then 8 else 0)
            if modBits != 3 then none
            else if mm == 1 && op.toNat == 0xD4 then
              some { cls := .safeAluOrSimd, len := 5 }
            else if mm == 1 && op.toNat == 0x7E then
              -- `vmovq r64, xmm`: destination GPR is `rmFull` -> MUST be caller-saved!
              if sqlIsCallerSavedGpr rmFull then some { cls := .safeAluOrSimd, len := 5 } else none
            else if (mm == 1 && op.toNat == 0x70) || (mm == 3 && op.toNat == 0x39) then
              match getB (pc + 5) with
              | some _ => some { cls := .safeAluOrSimd, len := 6 }
              | none => none
            else none
        | _, _, _, _ => none
      -- 4. 4-byte EVEX (`0x62`) AVX-512F instructions
      else if n0 == 0x62 then
        match getB (pc + 1), getB (pc + 2), getB (pc + 3), getB (pc + 4), getB (pc + 5) with
        | some p1, some _, some _, some op, some modrm =>
            let mm := p1.toNat % 4
            let bExt := (p1.toNat / 32) % 2 == 0
            let modBits := modrm.toNat / 64
            let rmLow := modrm.toNat % 8
            let rmFull := rmLow + (if bExt then 8 else 0)
            let opN := op.toNat
            if mm == 2 && opN == 0x7C && modBits == 3 then
              -- `vpbroadcastq zmm, r64`: source GPR must be caller-saved.
              if sqlIsCallerSavedGpr rmFull then some { cls := .safeAluOrSimd, len := 6 } else none
            else if mm == 1 && (opN == 0xEF || opN == 0xD4 || opN == 0xFB) && modBits == 3 then
              -- `vpxorq`, `vpaddq`, `vpsubq` zmm register-register
              some { cls := .safeAluOrSimd, len := 6 }
            else if mm == 3 && (opN == 0x25 || opN == 0x1F || opN == 0x3B) && modBits == 3 then
              -- `vpternlogq`, `vpcmpq`, `vextracti64x4` with imm8
              match getB (pc + 6) with
              | some _ => some { cls := .safeAluOrSimd, len := 7 }
              | none => none
            else if mm == 1 && opN == 0x6F && (modBits == 0 || modBits == 1) && rmLow != 4 then
              -- `vmovdqu64 zmm, [base + disp8*64]`: base GPR must be caller-saved!
              if !sqlIsCallerSavedGpr rmFull then none
              else if modBits == 0 then some { cls := .safeAluOrSimd, len := 6 }
              else match getB (pc + 6) with
                | some _ => some { cls := .safeAluOrSimd, len := 7 }
                | none => none
            else none
        | _, _, _, _, _ => none
      -- 5. Unconditional `jmp rel32` (`0xE9`)
      else if n0 == 0xE9 then
        match sqlReadLe32 getB (pc + 1) with
        | some rel => some { cls := .relBranch ((pc + 5 : Int) + sqlSignExt32 rel), len := 5 }
        | none => none
      -- 6. Standard x86-64 with optional REX (`0x40..0x4F`)
      else
        let hasRex := 0x40 ≤ n0 && n0 ≤ 0x4F
        let rexR := hasRex && ((n0 / 4) % 2 == 1)
        let rexX := hasRex && ((n0 / 2) % 2 == 1)
        let rexB := hasRex && (n0 % 2 == 1)
        let rexLen := if hasRex then 1 else 0
        let opPc := pc + rexLen
        match getB opPc with
        | none => none
        | some opB =>
            let opN := opB.toNat
            -- `mov r32, imm32` (`B8..BF`)
            if 0xB8 ≤ opN && opN ≤ 0xBF then
              let dstFull := (opN - 0xB8) + (if rexB then 8 else 0)
              if !sqlIsCallerSavedGpr dstFull then none
              else match sqlReadLe32 getB (opPc + 1) with
                | some _ => some { cls := .safeAluOrSimd, len := rexLen + 5 }
                | none => none
            -- Standard ALU / MOV / LEA (`01, 03, 09, 29, 31, 39, 85, 89, 8B, 8D`)
            else if opN == 0x01 || opN == 0x03 || opN == 0x09 || opN == 0x29 ||
                    opN == 0x31 || opN == 0x39 || opN == 0x85 || opN == 0x89 ||
                    opN == 0x8B || opN == 0x8D then
              match sqlCheckModrm getB (opPc + 1) rexR rexX rexB true with
              | some ml => some { cls := .safeAluOrSimd, len := rexLen + 1 + ml }
              | none => none
            -- `83 /ext ib` (`add`/`and`/`sub`/`cmp` imm8) and `C1 /ext ib` (`shl`/`shr` imm8)
            else if opN == 0x83 || opN == 0xC1 then
              match sqlCheckModrm getB (opPc + 1) rexR rexX rexB false with
              | some ml =>
                  match getB (opPc + 1 + ml) with
                  | some _ => some { cls := .safeAluOrSimd, len := rexLen + 1 + ml + 1 }
                  | none => none
              | none => none
            -- `81 /0 id` (`add r64, imm32`)
            else if opN == 0x81 then
              match getB (opPc + 1), sqlCheckModrm getB (opPc + 1) rexR rexX rexB false with
              | some m, some ml =>
                  if (m.toNat / 8) % 8 == 0 then
                    match sqlReadLe32 getB (opPc + 1 + ml) with
                    | some _ => some { cls := .safeAluOrSimd, len := rexLen + 1 + ml + 4 }
                    | none => none
                  else none
              | _, _ => none
            -- `F7 /0 id` (`test r32, imm32`) and `F7 /2` (`not r64`)
            else if opN == 0xF7 then
              match getB (opPc + 1), sqlCheckModrm getB (opPc + 1) rexR rexX rexB false with
              | some m, some ml =>
                  let regExt := (m.toNat / 8) % 8
                  if regExt == 2 then
                    some { cls := .safeAluOrSimd, len := rexLen + 1 + ml }
                  else if regExt == 0 then
                    match sqlReadLe32 getB (opPc + 1 + ml) with
                    | some _ => some { cls := .safeAluOrSimd, len := rexLen + 1 + ml + 4 }
                    | none => none
                  else none
              | _, _ => none
            -- Two-byte `0F` opcodes (`0F 8x` jcc rel32, `0F 4x` cmovcc, `0F B6` movzx u8)
            else if opN == 0x0F then
              match getB (opPc + 1) with
              | none => none
              | some op2 =>
                  let o2 := op2.toNat
                  if 0x80 ≤ o2 && o2 ≤ 0x8F && !hasRex then
                    match sqlReadLe32 getB (opPc + 2) with
                    | some rel => some { cls := .relBranch ((pc + 6 : Int) + sqlSignExt32 rel), len := 6 }
                    | none => none
                  else if (0x40 ≤ o2 && o2 ≤ 0x4F) || o2 == 0xB6 then
                    match sqlCheckModrm getB (opPc + 2) rexR rexX rexB true with
                    | some ml => some { cls := .safeAluOrSimd, len := rexLen + 2 + ml }
                    | none => none
                  else none
            else none

/-- Exact-boundary branch-target predicate: every relative branch target `tgt` must be non-negative
and an exact member of `allPcs` (the complete list of decoded instruction-start PCs from `pc = 0`).
Mid-instruction targets are rejected even if raw bytes at `tgt` look locally decodable! -/
def sqlInsnBoundaryOk (allPcs : List Nat) : SqlX86Class → Bool
  | .safeAluOrSimd => true
  | .retInsn => true
  | .relBranch tgt => decide (0 ≤ tgt) && allPcs.contains tgt.toNat

/-- Tail-recursive exact instruction-boundary & branch-target verifier:
walks `expectedPcs` sequentially from `pc`, eagerly asserting `pc == expectedPc` at EVERY step
(preventing lazy thunk chains in 8 MiB `nanoda_bin`), decoding a non-privileged caller-saved-only
instruction, and checking `sqlInsnBoundaryOk allPcs d.cls`.
When called with `pc = 0` and `expectedPcs = allPcs`, returning `some totalLen` proves BOTH:
1. `allPcs` is the exact, unique sequence of instruction-start PCs tiling `[0, totalLen)` from `0`, AND
2. EVERY relative branch target in the program is an exact member of `allPcs` (zero mid-instruction jumps). -/
def verifySqlPcsAndTargets (getB : Nat → Option UInt8) (allPcs : List Nat) :
    Nat → List Nat → Option Nat
  | pc, [] => some pc
  | pc, expectedPc :: rest =>
      if pc != expectedPc then
        none
      else
        match decodeSqlX86At getB pc with
        | none => none
        | some d =>
            if sqlInsnBoundaryOk allPcs d.cls then
              verifySqlPcsAndTargets getB allPcs (pc + d.len) rest
            else none

private theorem verifySqlPcsAndTargets_append (getB : Nat → Option UInt8)
    (allPcs : List Nat) (pc mid : Nat) (chunk1 chunk2 : List Nat)
    (h1 : verifySqlPcsAndTargets getB allPcs pc chunk1 = some mid) :
    verifySqlPcsAndTargets getB allPcs pc (chunk1 ++ chunk2) =
      verifySqlPcsAndTargets getB allPcs mid chunk2 := by
  induction chunk1 generalizing pc with
  | nil =>
      simp only [verifySqlPcsAndTargets, Option.some.injEq] at h1
      subst h1
      rfl
  | cons p rest ih =>
      simp only [List.cons_append]
      unfold verifySqlPcsAndTargets at h1
      rw [verifySqlPcsAndTargets]
      cases hNe : (pc != p)
      · simp only [hNe, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
        cases hDec : decodeSqlX86At getB pc with
        | none => rw [hDec] at h1; cases h1
        | some d =>
            rw [hDec] at h1
            cases hOk : sqlInsnBoundaryOk allPcs d.cls
            · simp [hOk] at h1
            · simp only [hOk, ↓reduceIte] at h1 ⊢
              exact ih (pc + d.len) h1
      · simp [hNe] at h1

-- Exact instruction-boundary PC lists (from `pc = 0`) & factored `<= 25`-instruction proofs
-- for all 4 native kernels (shallow for strict 8 MiB `nanoda_bin`!).

-- Kernel 1 (`sql_filter_sum_avx512`, 498 bytes, 92 instructions)
private def filtPcs0 : List Nat :=
  [0, 2, 5, 8, 14, 17, 23, 27, 33, 39, 45, 52, 58, 64, 70, 76, 82, 88, 94, 100, 104, 110, 116, 123]
private def filtPcs1 : List Nat :=
  [130, 137, 144, 151, 158, 165, 172, 179, 186, 193, 199, 205, 211, 217, 223, 229, 235, 241, 248, 252, 256, 262, 268, 274]
private def filtPcs2 : List Nat :=
  [280, 286, 292, 298, 302, 308, 314, 321, 328, 334, 340, 344, 348, 352, 358, 365, 370, 376, 381, 387, 392, 397, 404, 409]
private def filtPcs3 : List Nat :=
  [415, 420, 426, 431, 436, 439, 442, 448, 451, 454, 460, 463, 469, 473, 476, 480, 484, 490, 493, 497]

def sqlFilterInsnPcs : List Nat :=
  filtPcs0 ++ filtPcs1 ++ filtPcs2 ++ filtPcs3

private theorem filt_dec0 : verifySqlPcsAndTargets sqlFilterByte sqlFilterInsnPcs 0 filtPcs0 = some 130 := rfl
private theorem filt_dec1 : verifySqlPcsAndTargets sqlFilterByte sqlFilterInsnPcs 130 filtPcs1 = some 280 := rfl
private theorem filt_dec2 : verifySqlPcsAndTargets sqlFilterByte sqlFilterInsnPcs 280 filtPcs2 = some 415 := rfl
private theorem filt_dec3 : verifySqlPcsAndTargets sqlFilterByte sqlFilterInsnPcs 415 filtPcs3 = some 498 := rfl
private theorem filt_pcs_len : sqlFilterInsnPcs.length = 92 := rfl
private theorem filt_end_ret : decodeSqlX86At sqlFilterByte 497 = some { cls := .retInsn, len := 1 } := rfl
private theorem filt_len : sqlFilterSumAvx512Bytes.length = 498 := by
  unfold sqlFilterSumAvx512Bytes
  simp only [List.length_append]
  have h0 : sqlFilterSumAvx512Bytes_seg0.length = 64 := rfl
  have h1 : sqlFilterSumAvx512Bytes_seg1.length = 64 := rfl
  have h2 : sqlFilterSumAvx512Bytes_seg2.length = 64 := rfl
  have h3 : sqlFilterSumAvx512Bytes_seg3.length = 64 := rfl
  have h4 : sqlFilterSumAvx512Bytes_seg4.length = 64 := rfl
  have h5 : sqlFilterSumAvx512Bytes_seg5.length = 64 := rfl
  have h6 : sqlFilterSumAvx512Bytes_seg6.length = 64 := rfl
  have h7 : sqlFilterSumAvx512Bytes_seg7.length = 50 := rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Master byte-level decode & exact-boundary ABI-integrity theorem for `sql_filter_sum_avx512` (`498` bytes):
every single byte decodes contiguously into 92 non-privileged, caller-saved-only x86-64/AVX-512F
instructions (zero callee-saved clobbers, zero stack writes) whose exact instruction-start PCs from
`pc = 0` are `sqlFilterInsnPcs`, EVERY relative branch target is an exact member of `sqlFilterInsnPcs`
(zero mid-instruction jumps), and the final byte is `ret` (`0xC3`). -/
theorem sqlFilterSumAvx512_bytes_verified :
    sqlFilterSumAvx512Bytes.length = 498 ∧
    sqlFilterInsnPcs.length = 92 ∧
    verifySqlPcsAndTargets (fun i => sqlFilterSumAvx512Bytes[i]?) sqlFilterInsnPcs 0 sqlFilterInsnPcs = some 498 ∧
    decodeSqlX86At (fun i => sqlFilterSumAvx512Bytes[i]?) 497 = some { cls := .retInsn, len := 1 } := by
  have hFun : (fun i => sqlFilterSumAvx512Bytes[i]?) = sqlFilterByte := funext sqlFilterByte_eq
  rw [hFun]
  refine ⟨filt_len, filt_pcs_len, ?_, filt_end_ret⟩
  have c01 : verifySqlPcsAndTargets sqlFilterByte sqlFilterInsnPcs 0 (filtPcs0 ++ filtPcs1) = some 280 := by
    rw [verifySqlPcsAndTargets_append _ _ _ _ _ _ filt_dec0]; exact filt_dec1
  have c02 : verifySqlPcsAndTargets sqlFilterByte sqlFilterInsnPcs 0 ((filtPcs0 ++ filtPcs1) ++ filtPcs2) = some 415 := by
    rw [verifySqlPcsAndTargets_append _ _ _ _ _ _ c01]; exact filt_dec2
  have c03 : verifySqlPcsAndTargets sqlFilterByte sqlFilterInsnPcs 0 (((filtPcs0 ++ filtPcs1) ++ filtPcs2) ++ filtPcs3) = some 498 := by
    rw [verifySqlPcsAndTargets_append _ _ _ _ _ _ c02]; exact filt_dec3
  exact c03

-- Kernel 2 (`sql_btree_bsearch_x86`, 86 bytes, 25 instructions)
def sqlBtreeInsnPcs : List Nat :=
  [0, 2, 5, 8, 14, 17, 20, 24, 27, 31, 35, 38, 42, 46, 49, 55, 58, 64, 68, 71, 74, 77, 81, 82, 85]

private theorem btree_dec0 : verifySqlPcsAndTargets sqlBtreeByte sqlBtreeInsnPcs 0 sqlBtreeInsnPcs = some 86 := rfl
private theorem btree_pcs_len : sqlBtreeInsnPcs.length = 25 := rfl
private theorem btree_end_ret : decodeSqlX86At sqlBtreeByte 85 = some { cls := .retInsn, len := 1 } := rfl
private theorem btree_len : sqlBtreeBsearchX86Bytes.length = 86 := by
  unfold sqlBtreeBsearchX86Bytes
  simp only [List.length_append]
  have h0 : sqlBtreeBsearchX86Bytes_seg0.length = 64 := rfl
  have h1 : sqlBtreeBsearchX86Bytes_seg1.length = 22 := rfl
  rw [h0, h1]

/-- Master byte-level decode & exact-boundary ABI-integrity theorem for `sql_btree_bsearch_x86` (`86` bytes). -/
theorem sqlBtreeBsearchX86_bytes_verified :
    sqlBtreeBsearchX86Bytes.length = 86 ∧
    sqlBtreeInsnPcs.length = 25 ∧
    verifySqlPcsAndTargets (fun i => sqlBtreeBsearchX86Bytes[i]?) sqlBtreeInsnPcs 0 sqlBtreeInsnPcs = some 86 ∧
    decodeSqlX86At (fun i => sqlBtreeBsearchX86Bytes[i]?) 85 = some { cls := .retInsn, len := 1 } := by
  have hFun : (fun i => sqlBtreeBsearchX86Bytes[i]?) = sqlBtreeByte := funext sqlBtreeByte_eq
  rw [hFun]
  exact ⟨btree_len, btree_pcs_len, btree_dec0, btree_end_ret⟩

-- Kernel 3 (`sql_varint_batch_x86`, 163 bytes, 37 instructions)
private def varintPcs0 : List Nat :=
  [0, 2, 5, 8, 14, 17, 23, 28, 35, 41, 45, 49, 53, 58, 62, 66, 72, 75, 81, 86, 90, 94, 101, 107]
private def varintPcs1 : List Nat :=
  [111, 114, 118, 124, 127, 133, 138, 142, 146, 149, 153, 157, 162]

def sqlVarintInsnPcs : List Nat :=
  varintPcs0 ++ varintPcs1

private theorem varint_dec0 : verifySqlPcsAndTargets sqlVarintByte sqlVarintInsnPcs 0 varintPcs0 = some 111 := rfl
private theorem varint_dec1 : verifySqlPcsAndTargets sqlVarintByte sqlVarintInsnPcs 111 varintPcs1 = some 163 := rfl
private theorem varint_pcs_len : sqlVarintInsnPcs.length = 37 := rfl
private theorem varint_end_ret : decodeSqlX86At sqlVarintByte 162 = some { cls := .retInsn, len := 1 } := rfl
private theorem varint_len : sqlVarintBatchX86Bytes.length = 163 := by
  unfold sqlVarintBatchX86Bytes
  simp only [List.length_append]
  have h0 : sqlVarintBatchX86Bytes_seg0.length = 64 := rfl
  have h1 : sqlVarintBatchX86Bytes_seg1.length = 64 := rfl
  have h2 : sqlVarintBatchX86Bytes_seg2.length = 35 := rfl
  rw [h0, h1, h2]

/-- Master byte-level decode & exact-boundary ABI-integrity theorem for `sql_varint_batch_x86` (`163` bytes). -/
theorem sqlVarintBatchX86_bytes_verified :
    sqlVarintBatchX86Bytes.length = 163 ∧
    sqlVarintInsnPcs.length = 37 ∧
    verifySqlPcsAndTargets (fun i => sqlVarintBatchX86Bytes[i]?) sqlVarintInsnPcs 0 sqlVarintInsnPcs = some 163 ∧
    decodeSqlX86At (fun i => sqlVarintBatchX86Bytes[i]?) 162 = some { cls := .retInsn, len := 1 } := by
  have hFun : (fun i => sqlVarintBatchX86Bytes[i]?) = sqlVarintByte := funext sqlVarintByte_eq
  rw [hFun]
  refine ⟨varint_len, varint_pcs_len, ?_, varint_end_ret⟩
  have c01 : verifySqlPcsAndTargets sqlVarintByte sqlVarintInsnPcs 0 (varintPcs0 ++ varintPcs1) = some 163 := by
    rw [verifySqlPcsAndTargets_append _ _ _ _ _ _ varint_dec0]; exact varint_dec1
  exact c01

-- Kernel 4 (`sql_wal_checksum_x86`, 150 bytes, 44 instructions)
private def walPcs0 : List Nat :=
  [0, 2, 4, 8, 14, 16, 20, 23, 25, 29, 32, 36, 39, 41, 45, 48, 52, 55, 57, 61, 64, 68, 71, 73]
private def walPcs1 : List Nat :=
  [77, 81, 85, 89, 95, 98, 104, 106, 110, 113, 115, 119, 123, 127, 133, 136, 140, 142, 146, 149]

def sqlWalInsnPcs : List Nat :=
  walPcs0 ++ walPcs1

private theorem wal_dec0 : verifySqlPcsAndTargets sqlWalByte sqlWalInsnPcs 0 walPcs0 = some 77 := rfl
private theorem wal_dec1 : verifySqlPcsAndTargets sqlWalByte sqlWalInsnPcs 77 walPcs1 = some 150 := rfl
private theorem wal_pcs_len : sqlWalInsnPcs.length = 44 := rfl
private theorem wal_end_ret : decodeSqlX86At sqlWalByte 149 = some { cls := .retInsn, len := 1 } := rfl
private theorem wal_len : sqlWalChecksumX86Bytes.length = 150 := by
  unfold sqlWalChecksumX86Bytes
  simp only [List.length_append]
  have h0 : sqlWalChecksumX86Bytes_seg0.length = 64 := rfl
  have h1 : sqlWalChecksumX86Bytes_seg1.length = 64 := rfl
  have h2 : sqlWalChecksumX86Bytes_seg2.length = 22 := rfl
  rw [h0, h1, h2]

/-- Master byte-level decode & exact-boundary ABI-integrity theorem for `sql_wal_checksum_x86` (`150` bytes). -/
theorem sqlWalChecksumX86_bytes_verified :
    sqlWalChecksumX86Bytes.length = 150 ∧
    sqlWalInsnPcs.length = 44 ∧
    verifySqlPcsAndTargets (fun i => sqlWalChecksumX86Bytes[i]?) sqlWalInsnPcs 0 sqlWalInsnPcs = some 150 ∧
    decodeSqlX86At (fun i => sqlWalChecksumX86Bytes[i]?) 149 = some { cls := .retInsn, len := 1 } := by
  have hFun : (fun i => sqlWalChecksumX86Bytes[i]?) = sqlWalByte := funext sqlWalByte_eq
  rw [hFun]
  refine ⟨wal_len, wal_pcs_len, ?_, wal_end_ret⟩
  have c01 : verifySqlPcsAndTargets sqlWalByte sqlWalInsnPcs 0 (walPcs0 ++ walPcs1) = some 150 := by
    rw [verifySqlPcsAndTargets_append _ _ _ _ _ _ wal_dec0]; exact wal_dec1
  exact c01

/-- Concrete tampered-bytecode refutations: injecting `syscall` (`0x0F 0x05`), `hlt` (`0xF4`),
a callee-saved `%rbx` write (`xor ebx, ebx` = `0x31 0xDB`), or a stack-pointer `%rsp` write
(`sub rsp, 8` = `0x48 0x83 0xEC 0x08`) is immediately rejected by `decodeSqlX86At`. -/
theorem neg_sql_tampered_opcodes_rejected :
    decodeSqlX86At (fun i => ([0x0F, 0x05] : List UInt8)[i]?) 0 = none ∧
    decodeSqlX86At (fun i => ([0xF4] : List UInt8)[i]?) 0 = none ∧
    decodeSqlX86At (fun i => ([0x31, 0xDB] : List UInt8)[i]?) 0 = none ∧
    decodeSqlX86At (fun i => ([0x48, 0x83, 0xEC, 0x08] : List UInt8)[i]?) 0 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

private def badMidJumpProg : List UInt8 :=
  [0xE9, 0x01, 0x00, 0x00, 0x00, 0xB8, 0xC3, 0x00, 0x00, 0x00]

private theorem badMidJump_dec0 :
    decodeSqlX86At (fun i => badMidJumpProg[i]?) 0 = some { cls := .relBranch 6, len := 5 } := by
  simp [decodeSqlX86At, badMidJumpProg, sqlReadLe32, sqlSignExt32]
private theorem badMidJump_dec5 :
    decodeSqlX86At (fun i => badMidJumpProg[i]?) 5 = some { cls := .safeAluOrSimd, len := 5 } := rfl
private theorem badMidJump_dec10 :
    decodeSqlX86At (fun i => badMidJumpProg[i]?) 10 = none := rfl

/-- Universal mid-instruction jump-target negative control:
`jmp +1; mov eax, 0x000000C3` (`E9 01 00 00 00  B8 C3 00 00 00`) jumps to `pc = 6`, whose raw
byte `0xC3` (`ret`) decodes locally via `decodeSqlX86At`, YET for EVERY candidate PC list `pcs`,
`verifySqlPcsAndTargets` rejects it fail-closed (`≠ some 10`) because the only valid instruction
boundaries from `pc = 0` are `[0, 5]` and `6 ∉ [0, 5]`! -/
theorem neg_sql_mid_insn_branch_target_rejected :
    (decodeSqlX86At (fun i => badMidJumpProg[i]?) 6).isSome = true ∧
    verifySqlPcsAndTargets (fun i => badMidJumpProg[i]?) [0, 5] 0 [0, 5] = none ∧
    (∀ pcs : List Nat, verifySqlPcsAndTargets (fun i => badMidJumpProg[i]?) pcs 0 pcs ≠ some 10) := by
  refine ⟨rfl, rfl, ?_⟩
  intro pcs hOk
  cases pcs with
  | nil => simp [verifySqlPcsAndTargets] at hOk
  | cons p0 rest0 =>
      unfold verifySqlPcsAndTargets at hOk
      by_cases hp0 : p0 = 0
      · subst hp0
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, badMidJump_dec0] at hOk
        cases hOk0 : sqlInsnBoundaryOk (0 :: rest0) (.relBranch 6)
        · simp [hOk0] at hOk
        · simp only [hOk0, ↓reduceIte, Nat.zero_add] at hOk
          cases rest0 with
          | nil => simp [verifySqlPcsAndTargets] at hOk
          | cons p1 rest1 =>
              unfold verifySqlPcsAndTargets at hOk
              by_cases hp1 : p1 = 5
              · subst hp1
                simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, badMidJump_dec5, sqlInsnBoundaryOk] at hOk
                cases rest1 with
                | nil => simp [sqlInsnBoundaryOk] at hOk0
                | cons p2 rest2 =>
                    unfold verifySqlPcsAndTargets at hOk
                    by_cases hp2 : p2 = 10
                    · subst hp2
                      simp only [show (5 + 5 : Nat) = 10 by rfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, badMidJump_dec10] at hOk
                      cases hOk
                    · have hNe2 : (10 != p2) = true := bne_iff_ne.mpr (Ne.symm hp2)
                      simp only [show (5 + 5 : Nat) = 10 by rfl, hNe2, ↓reduceIte] at hOk
                      cases hOk
              · have hNe1 : (5 != p1) = true := bne_iff_ne.mpr (Ne.symm hp1)
                simp only [hNe1, ↓reduceIte] at hOk
                cases hOk
      · have hNe0 : (0 != p0) = true := bne_iff_ne.mpr (Ne.symm hp0)
        simp only [hNe0, ↓reduceIte] at hOk
        cases hOk

end NobleSqliteCoreByteProof
