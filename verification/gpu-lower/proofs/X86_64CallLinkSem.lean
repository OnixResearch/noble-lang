/-
  X86_64CallLinkSem.lean — NSSA-1 Generic Compositional `call` & Hash-Bound Linking

  Pure Lean 4.35 kernel semantics & single-pass generic validator for arbitrary-size
  scalar Noble SSA callers invoking separately certified x86_64 / AVX-512 leaf kernels
  by canonical BLAKE3 identity (`CalleeContract` / `LinkEntry`), with ZERO bespoke
  per-function Lean proof scripts and O(N) linear `nanoda_bin` (8 MB stack) scaling.

  Axiom footprint: strictly ⊆ `["propext", "Classical.choice", "Quot.sound"]`
  (0 `sorryAx`, 0 `Lean.ofReduceBool` / `bv_decide` native axioms).
-/

import NobleMemSem
import X86_64MemSem
import X86_64LoopInv
import X86_64Avx2Sem
import X86_64Fnv1aSem
import X86_64MemEqSem
import X86_64CksumSem
import X86_64RespIndexSem

namespace X86_64CallLinkSem

open NobleMemSem
open X86_64MemSem
open X86_64LoopInv
open X86_64Avx2Sem

/-! ============================================================================
    SECTION 1: Entry Extent Preconditions, Stack/Mem Disjointness,
               Opaque Exported `CalleeContract`, `LinkEnv`, and Leaf Adapters
    ============================================================================ -/

/-- Select the `i`-th System V AMD64 scalar argument (`rdi=0, rsi=1, rdx=2, rcx=3`). -/
@[simp] def argAt4 (a0 a1 a2 a3 : BitVec 64) : Nat → BitVec 64
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | _ => 0#64

/-- Narrowed-readable span authorization: every byte in `[base, base + len)` lies inside some
readable range of the caller, and `[base, base + len)` does not wrap 64-bit address space. -/
def spanAuthorized (base len : BitVec 64) (ranges : List MemRange) : Prop :=
  noWrapB (base, len) = true ∧
  (∀ off : Nat, off < len.toNat → inAnyRangeSpanB (base + BitVec.ofNat 64 off) 1 ranges = true)

/-- Contiguous single-range containment: `[base, base + len)` does not wrap 64-bit address space
and either is empty (`len = 0`) or lies completely inside a single range in `ranges`.
Implies BOTH `spanAuthorized` AND multi-byte `inAnyRangeSpanB (base + off) w ranges = true`
for every sub-span `[off, off + w) ⊆ [0, len)`. -/
def spanInRanges (base len : BitVec 64) (ranges : List MemRange) : Prop :=
  noWrapB (base, len) = true ∧
  (len = 0#64 ∨ inAnyRangeSpanB base len.toNat ranges = true)

private theorem inAnyRangeSpanB_iff_exists (addr : BitVec 64) (w : Nat) (ranges : List MemRange) :
    inAnyRangeSpanB addr w ranges = true ↔ ∃ r ∈ ranges, inRangeSpanB addr w r = true := by
  induction ranges with
  | nil => simp [inAnyRangeSpanB]
  | cons r rs ih =>
    simp only [inAnyRangeSpanB, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, ih]

private theorem noWrapB_iff_add_lt (r : MemRange) :
    noWrapB r = true ↔ r.2.toNat = 0 ∨ r.1.toNat + r.2.toNat ≤ 2 ^ 64 := by
  unfold noWrapB
  simp only [Bool.or_eq_true, beq_iff_eq, BitVec.ule, decide_eq_true_eq]
  have h1 := r.1.isLt
  have h2 := r.2.isLt
  by_cases hz : r.2 = 0#64
  · exact ⟨fun _ => Or.inl (by rw [hz]; rfl), fun _ => Or.inl hz⟩
  · have hnz : r.2.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
    have hsub1 : (r.2 - 1#64).toNat = r.2.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp; omega
    have hadd : (r.1 + (r.2 - 1#64)).toNat = (r.1.toNat + (r.2.toNat - 1)) % 2 ^ 64 := by
      rw [BitVec.toNat_add, hsub1]
    constructor
    · intro h
      rcases h with h | h
      · exact absurd h hz
      · right; rw [hadd] at h
        by_cases hlt : r.1.toNat + (r.2.toNat - 1) < 2 ^ 64
        · omega
        · have hmod : (r.1.toNat + (r.2.toNat - 1)) % 2 ^ 64 = r.1.toNat + (r.2.toNat - 1) - 2 ^ 64 := by
            have : r.1.toNat + (r.2.toNat - 1) < 2 * 2 ^ 64 := by omega
            omega
          omega
    · intro h
      rcases h with h | h
      · exact absurd h hnz
      · right; rw [hadd]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega

private theorem inRangeSpanB_subspan {base len : BitVec 64} {r : MemRange} {off w : Nat}
    (h : inRangeSpanB base len.toNat r = true)
    (hoff : off + w ≤ len.toNat) (hw : w < 2 ^ 64) :
    inRangeSpanB (base + BitVec.ofNat 64 off) w r = true := by
  unfold inRangeSpanB at h ⊢
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq] at h ⊢
  rcases h with ⟨hlen_le, hdiff_le⟩
  have hlen_lt := len.isLt
  have hr2_lt := r.2.isLt
  have hbase_lt := base.isLt
  have hr1_lt := r.1.isLt
  have hlen_nat : (BitVec.ofNat 64 len.toNat).toNat = len.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt]
  have hw_nat : (BitVec.ofNat 64 w).toNat = w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  rw [hlen_nat] at hlen_le
  have hr2_sub_len : (r.2 - BitVec.ofNat 64 len.toNat).toNat = r.2.toNat - len.toNat := by
    rw [BitVec.toNat_sub, hlen_nat]; omega
  rw [hr2_sub_len] at hdiff_le
  have hr2_sub_w : (r.2 - BitVec.ofNat 64 w).toNat = r.2.toNat - w := by
    rw [BitVec.toNat_sub, hw_nat]; omega
  have hbase_off_sub : (base + BitVec.ofNat 64 off - r.1).toNat = (base - r.1).toNat + off := by
    have heq : base + BitVec.ofNat 64 off - r.1 = (base - r.1) + BitVec.ofNat 64 off := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : (2 ^ 64 - r.1.toNat + (base.toNat + off % 2 ^ 64) % 2 ^ 64) % 2 ^ 64 =
                (2 ^ 64 - r.1.toNat + base.toNat + off % 2 ^ 64) % 2 ^ 64 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have h2 : ((2 ^ 64 - r.1.toNat + base.toNat) % 2 ^ 64 + off % 2 ^ 64) % 2 ^ 64 =
                (2 ^ 64 - r.1.toNat + base.toNat + off % 2 ^ 64) % 2 ^ 64 := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      rw [h1, h2]
    rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [hw_nat, hr2_sub_w, hbase_off_sub]
  exact ⟨by omega, by omega⟩

theorem spanInRanges_subspan {base len : BitVec 64} {ranges : List MemRange} {off w : Nat}
    (h : spanInRanges base len ranges) (hoff : off + w ≤ len.toNat) (hw : 0 < w) (hw_lt : w < 2 ^ 64) :
    inAnyRangeSpanB (base + BitVec.ofNat 64 off) w ranges = true := by
  rcases h with ⟨_, hzero | hin⟩
  · subst hzero; simp at hoff; omega
  · rcases (inAnyRangeSpanB_iff_exists base len.toNat ranges).mp hin with ⟨r, hr, hspan⟩
    exact (inAnyRangeSpanB_iff_exists _ _ ranges).mpr ⟨r, hr, inRangeSpanB_subspan hspan hoff hw_lt⟩

theorem spanInRanges_slice {base len subLen : BitVec 64} {ranges : List MemRange} {off : Nat}
    (h : spanInRanges base len ranges) (hoff : off + subLen.toNat ≤ len.toNat) :
    spanInRanges (base + BitVec.ofNat 64 off) subLen ranges := by
  rcases h with ⟨hwrap, hzero | hin⟩
  · subst hzero
    have hsub0 : subLen = 0#64 := BitVec.eq_of_toNat_eq (by simp at hoff ⊢; omega)
    subst hsub0
    exact ⟨by simp [noWrapB], Or.inl rfl⟩
  · have hwrap_nat : len.toNat = 0 ∨ base.toNat + len.toNat ≤ 2 ^ 64 := by
      simpa using (noWrapB_iff_add_lt (base, len)).mp hwrap
    have hbase_lt := base.isLt
    have hlen_lt := len.isLt
    have hsub_lt := subLen.isLt
    have hwrap_sub : noWrapB (base + BitVec.ofNat 64 off, subLen) = true := by
      apply (noWrapB_iff_add_lt (base + BitVec.ofNat 64 off, subLen)).mpr
      dsimp only
      by_cases hs0 : subLen.toNat = 0
      · exact Or.inl hs0
      · right
        rcases hwrap_nat with hlen0 | hsum_le
        · omega
        · rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
          omega
    by_cases hs0 : subLen = 0#64
    · exact ⟨hwrap_sub, Or.inl hs0⟩
    · refine ⟨hwrap_sub, Or.inr ?_⟩
      rcases (inAnyRangeSpanB_iff_exists base len.toNat ranges).mp hin with ⟨r, hr, hspan⟩
      exact (inAnyRangeSpanB_iff_exists _ _ ranges).mpr ⟨r, hr, inRangeSpanB_subspan hspan hoff hsub_lt⟩

theorem spanInRanges_to_spanAuthorized {base len : BitVec 64} {ranges : List MemRange}
    (h : spanInRanges base len ranges) : spanAuthorized base len ranges :=
  ⟨h.1, fun off hoff => spanInRanges_subspan h (by omega) (by omega) (by omega)⟩

/-- Masked power-of-two-stride table extent specification (e.g. open-addressed KV table
where `entry_ptr = base + ((idx & mask) << strideShift)` and optionally each entry holds
an indirect readable buffer pointer/length pair at `+indirPtrOff` / `+indirLenOff`). -/
structure TableExtentSpec where
  baseArgIdx  : Nat
  maskArgIdx  : Nat
  strideShift : Nat
  maxMask     : Nat
  indirPtrOff : Option Nat := none
  indirLenOff : Option Nat := none
  deriving DecidableEq, Repr

/-- Public entry extent precondition descriptor for a `ScalarCallProg` (consumer-owned and
checked reflectively by `checkProgSafe`). -/
structure EntryExtentPre where
  readableConst  : List (Nat × Nat) := []        -- (argIdx, minBytes)
  writableConst  : List (Nat × Nat) := []        -- (argIdx, minBytes)
  readableSlices : List (Nat × Nat × Nat) := []  -- (ptrArgIdx, lenArgIdx, maxLen)
  readableTables : List TableExtentSpec := []    -- masked stride tables (+ optional indirect spans)
  argBounds      : List (Nat × Nat × Nat) := []  -- (argIdx, lo, hi)
  deriving DecidableEq, Repr

def TableExtentSat (t : TableExtentSpec) (a0 a1 a2 a3 : BitVec 64)
    (mem : Mem) (readable : List MemRange) : Prop :=
  let base := argAt4 a0 a1 a2 a3 t.baseArgIdx
  let mask := argAt4 a0 a1 a2 a3 t.maskArgIdx
  let stride := 2 ^ t.strideShift
  t.strideShift < 30 ∧
  mask.toNat ≤ t.maxMask ∧
  (t.maxMask + 1) * stride < 2 ^ 62 ∧
  spanInRanges base (BitVec.ofNat 64 ((mask.toNat + 1) * stride)) readable ∧
  (match t.indirPtrOff, t.indirLenOff with
   | some pOff, some lOff =>
     ∀ idx : Nat, idx ≤ mask.toNat →
       let ep := base + BitVec.ofNat 64 (idx * stride)
       let epPtr := readU64 mem (ep + BitVec.ofNat 64 pOff)
       let epLen := readU64 mem (ep + BitVec.ofNat 64 lOff)
       epLen.toNat < 2 ^ 62 → spanInRanges epPtr epLen readable
   | _, _ => True)

/-- Semantic meaning of `EntryExtentPre` on raw System V AMD64 arguments `(a0..a3, mem, readable, writable)`. -/
def EntryPreSatRaw (pre : EntryExtentPre)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) (readable writable : List MemRange) : Prop :=
  (∀ p ∈ pre.readableConst,
    p.2 < 2 ^ 62 ∧ spanInRanges (argAt4 a0 a1 a2 a3 p.1) (BitVec.ofNat 64 p.2) readable) ∧
  (∀ p ∈ pre.writableConst,
    p.2 < 2 ^ 62 ∧ noWrapB (argAt4 a0 a1 a2 a3 p.1, BitVec.ofNat 64 p.2) = true ∧
    (argAt4 a0 a1 a2 a3 p.1, BitVec.ofNat 64 p.2) ∈ writable) ∧
  (∀ s ∈ pre.readableSlices,
    s.2.2 < 2 ^ 62 ∧
    (argAt4 a0 a1 a2 a3 s.2.1).toNat ≤ s.2.2 ∧
    spanInRanges (argAt4 a0 a1 a2 a3 s.1) (argAt4 a0 a1 a2 a3 s.2.1) readable) ∧
  (∀ t ∈ pre.readableTables, TableExtentSat t a0 a1 a2 a3 mem readable) ∧
  (∀ b ∈ pre.argBounds,
    b.2.1 ≤ (argAt4 a0 a1 a2 a3 b.1).toNat ∧ (argAt4 a0 a1 a2 a3 b.1).toNat ≤ b.2.2)

/-- Semantic meaning of `EntryExtentPre` on an ABI initial state `init` and `writable` ranges. -/
def EntryPreSat (pre : EntryExtentPre) (init : MemAbiInitState) (writable : List MemRange) : Prop :=
  EntryPreSatRaw pre init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable

/-- The caller's stack byte range `[rsp0 - stackLimit, rsp0 + 8)` covering the return address slot
and the full `stackLimit` bytes of caller+callee stack frames. -/
def stackRange (rsp0 : BitVec 64) (stackLimit : Nat) : MemRange :=
  (rsp0 - BitVec.ofNat 64 stackLimit, BitVec.ofNat 64 (stackLimit + 8))

/-- Explicit stack/memory non-aliasing hypothesis: the stack region `[rsp0 - stackLimit, rsp0 + 8)`
does not wrap 64-bit address space and is strictly disjoint from every readable and writable range.
Justifies modeling `CallLinkState.stackMem` separately from `CallLinkState.mem` against unified
x86_64 virtual memory (`stackMem_mem_unified_disjoint`). -/
def StackMemDisjoint (rsp0 : BitVec 64) (stackLimit : Nat)
    (readable writable : List MemRange) : Prop :=
  stackLimit + 8 < 2 ^ 64 ∧
  stackLimit ≤ rsp0.toNat ∧
  noWrapB (stackRange rsp0 stackLimit) = true ∧
  (∀ r ∈ readable, noWrapB r = true ∧ rangesDisjointB r (stackRange rsp0 stackLimit) = true) ∧
  (∀ r ∈ writable, noWrapB r = true ∧ rangesDisjointB r (stackRange rsp0 stackLimit) = true)

private theorem inRangeSpanB_disjoint_ne {r1 r2 : MemRange} {addr : BitVec 64} {w j off : Nat}
    (hw1 : noWrapB r1 = true) (hw2 : noWrapB r2 = true)
    (hdisj : rangesDisjointB r1 r2 = true)
    (hin : inRangeSpanB addr w r1 = true)
    (hj : j < w) (hw_lt : w < 2 ^ 64) (hoff : off < r2.2.toNat) :
    addr + BitVec.ofNat 64 j ≠ r2.1 + BitVec.ofNat 64 off := by
  have hr1_nat := (noWrapB_iff_add_lt r1).mp hw1
  have hr2_nat := (noWrapB_iff_add_lt r2).mp hw2
  unfold inRangeSpanB at hin
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq] at hin
  rcases hin with ⟨hw_le, hdiff_le⟩
  have hw_nat : (BitVec.ofNat 64 w).toNat = w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw_lt]
  rw [hw_nat] at hw_le
  have hr1_pos : 0 < r1.2.toNat := by omega
  have hr2_pos : 0 < r2.2.toNat := by omega
  have hr1_le : r1.1.toNat + r1.2.toNat ≤ 2 ^ 64 := by rcases hr1_nat with h | h <;> omega
  have hr2_le : r2.1.toNat + r2.2.toNat ≤ 2 ^ 64 := by rcases hr2_nat with h | h <;> omega
  have hr1_ne0 : (r1.2 == 0#64) = false := beq_false_of_ne (fun h => by rw [h] at hr1_pos; simp at hr1_pos)
  have hr2_ne0 : (r2.2 == 0#64) = false := beq_false_of_ne (fun h => by rw [h] at hr2_pos; simp at hr2_pos)
  unfold rangesDisjointB at hdisj
  simp only [hr1_ne0, hr2_ne0, Bool.false_or, Bool.or_eq_true, BitVec.ult, decide_eq_true_eq] at hdisj
  have hend1 : (r1.1 + (r1.2 - 1#64)).toNat = r1.1.toNat + r1.2.toNat - 1 := by
    have hs : (r1.2 - 1#64).toNat = r1.2.toNat - 1 := by rw [BitVec.toNat_sub]; simp; omega
    rw [BitVec.toNat_add, hs, Nat.mod_eq_of_lt (by omega)]; omega
  have hend2 : (r2.1 + (r2.2 - 1#64)).toNat = r2.1.toNat + r2.2.toNat - 1 := by
    have hs : (r2.2 - 1#64).toNat = r2.2.toNat - 1 := by rw [BitVec.toNat_sub]; simp; omega
    rw [BitVec.toNat_add, hs, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hend1, hend2] at hdisj
  have hr1_sub_w : (r1.2 - BitVec.ofNat 64 w).toNat = r1.2.toNat - w := by
    rw [BitVec.toNat_sub, hw_nat]; omega
  rw [hr1_sub_w] at hdiff_le
  have haddr_bounds : r1.1.toNat ≤ (addr + BitVec.ofNat 64 j).toNat ∧
      (addr + BitVec.ofNat 64 j).toNat < r1.1.toNat + r1.2.toNat := by
    have hsub_eq : addr = r1.1 + (addr - r1.1) := by
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    have hj_nat : (BitVec.ofNat 64 j).toNat = j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hsum : (addr + BitVec.ofNat 64 j).toNat = r1.1.toNat + (addr - r1.1).toNat + j := by
      conv => lhs; rw [hsub_eq, BitVec.add_assoc]
      rw [BitVec.toNat_add, BitVec.toNat_add, hj_nat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    omega
  have hr2_off_nat : (r2.1 + BitVec.ofNat 64 off).toNat = r2.1.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
  intro heq
  have hnat := congrArg BitVec.toNat heq
  rw [hr2_off_nat] at hnat
  omega

/-- Unified-memory disjointness corollary: under `StackMemDisjoint`, NO byte accessed by any
authorized load (`inAnyRangeSpanB addr w readable = true`) can ever alias ANY byte inside
`stackRange rsp0 stackLimit = [rsp0 - stackLimit, rsp0 + 8)`. -/
theorem stackMem_mem_unified_disjoint
    {rsp0 : BitVec 64} {stackLimit : Nat} {readable writable : List MemRange}
    (hdisj : StackMemDisjoint rsp0 stackLimit readable writable)
    {addr : BitVec 64} {w : Nat} (hw_lt : w < 2 ^ 64)
    (hauth : inAnyRangeSpanB addr w readable = true)
    (j : Nat) (hj : j < w) (off : Nat) (hoff : off < stackLimit + 8) :
    addr + BitVec.ofNat 64 j ≠ (stackRange rsp0 stackLimit).1 + BitVec.ofNat 64 off := by
  rcases hdisj with ⟨hlim_lt, _, hwrap_s, hread_disj, _⟩
  rcases (inAnyRangeSpanB_iff_exists addr w readable).mp hauth with ⟨r, hr, hspan⟩
  rcases hread_disj r hr with ⟨hwrap_r, hr_disj⟩
  have hoff' : off < (stackRange rsp0 stackLimit).2.toNat := by
    simp only [stackRange, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlim_lt]
    exact hoff
  exact inRangeSpanB_disjoint_ne hwrap_r hwrap_s hr_disj hspan hj hw_lt hoff'

/-- Opaque exported specification of a separately certified callee kernel.
Callers depend ONLY on `CalleeContract` — never on the callee's instruction trace. -/
structure CalleeContract where
  fnHash           : String
  arity            : Nat
  precond          : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → List MemRange → List MemRange → Prop
  specRet          : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → BitVec 64
  specMem          : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → Mem
  calleeStackBytes : Nat
  calleeFuel       : Nat → Nat
  arity_ok         :
    ∀ a0 a1 a2 a3 b0 b1 b2 b3 mem r w,
      (0 < arity → a0 = b0) →
      (1 < arity → a1 = b1) →
      (2 < arity → a2 = b2) →
      (3 < arity → a3 = b3) →
      (precond a0 a1 a2 a3 mem r w ↔ precond b0 b1 b2 b3 mem r w) ∧
      specRet a0 a1 a2 a3 mem = specRet b0 b1 b2 b3 mem ∧
      specMem a0 a1 a2 a3 mem = specMem b0 b1 b2 b3 mem := by
        intro _ _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3
        repeat first | subst h0 | subst h1 | subst h2 | subst h3
        exact ⟨Iff.rfl, rfl, rfl⟩
  entryPre         : Option EntryExtentPre := none
  entryPre_sound   :
    ∀ pre a0 a1 a2 a3 mem r w,
      entryPre = some pre →
      EntryPreSatRaw pre a0 a1 a2 a3 mem r w →
      precond a0 a1 a2 a3 mem r w := by
        intro _ _ _ _ _ _ _ _ h; cases h
  readOnly         : Bool := false
  readOnly_sound   :
    readOnly = true →
      ∀ a0 a1 a2 a3 mem, specMem a0 a1 a2 a3 mem = mem := by
        intro h; cases h
  calleeStepBound  : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem → Nat := fun _ _ _ _ _ => 0
  calleeStepBound_arity_ok :
    ∀ a0 a1 a2 a3 b0 b1 b2 b3 mem,
      (0 < arity → a0 = b0) →
      (1 < arity → a1 = b1) →
      (2 < arity → a2 = b2) →
      (3 < arity → a3 = b3) →
      calleeStepBound a0 a1 a2 a3 mem = calleeStepBound b0 b1 b2 b3 mem := by
        intro _ _ _ _ _ _ _ _ _ _ _ _ _; rfl

/-- One entry in a caller's hash-bound link table: maps a callee entry byte offset
(relative to caller start `pc = 0`) to its exported `CalleeContract`. -/
structure LinkEntry where
  targetOff : Nat
  contract  : CalleeContract

/-- Target-address lookup environment used by the compositional `call rel32` rule. -/
abbrev LinkEnv := BitVec 64 → Option CalleeContract

def mkLinkEnv (table : List LinkEntry) : LinkEnv :=
  fun target =>
    match table.find? (fun e => BitVec.ofNat 64 e.targetOff == target) with
    | some e => some e.contract
    | none   => none

/-- Check that every link entry has a distinct `targetOff < 2^31` and `arity ≤ 4`. -/
def linkTargetsDistinctAux : List LinkEntry → List Nat → Bool
  | [], _ => true
  | e :: es, seen =>
    (e.targetOff < 2 ^ 31) &&
    (e.contract.arity ≤ 4) &&
    !(seen.contains e.targetOff) &&
    linkTargetsDistinctAux es (e.targetOff :: seen)

def linkTableWellFormed (table : List LinkEntry) : Bool :=
  linkTargetsDistinctAux table []

private theorem linkTargetsDistinctAux_not_mem {es : List LinkEntry} {seen : List Nat} {x : Nat}
    (h : linkTargetsDistinctAux es seen = true) (hx : x ∈ seen) :
    ∀ e ∈ es, e.targetOff ≠ x := by
  induction es generalizing seen with
  | nil => intro e he; cases he
  | cons a as ih =>
    simp only [linkTargetsDistinctAux, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨_, _⟩, hnot⟩, hrest⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · intro heq
      subst heq
      have hc : seen.contains e.targetOff = true := List.contains_iff_mem.mpr hx
      rw [hc] at hnot
      exact Bool.noConfusion hnot
    · exact ih hrest (List.mem_cons_of_mem _ hx) e hmem

private theorem linkTargetsDistinctAux_bound {es : List LinkEntry} {seen : List Nat}
    (h : linkTargetsDistinctAux es seen = true) :
    ∀ e ∈ es, e.targetOff < 2 ^ 31 ∧ e.contract.arity ≤ 4 := by
  induction es generalizing seen with
  | nil => intro e he; cases he
  | cons a as ih =>
    simp only [linkTargetsDistinctAux, Bool.and_eq_true, decide_eq_true_eq] at h
    intro e he
    rcases List.mem_cons.mp he with rfl | hmem
    · exact ⟨h.1.1.1, h.1.1.2⟩
    · exact ih h.2 e hmem

private theorem find_linkEntry_unique_aux :
    ∀ (es : List LinkEntry) (seen : List Nat) (idx : Nat) (e : LinkEntry),
      linkTargetsDistinctAux es seen = true →
      es[idx]? = some e →
      es.find? (fun x => BitVec.ofNat 64 x.targetOff == BitVec.ofNat 64 e.targetOff) = some e
  | [], _, _, _, _, hget => by simp at hget
  | a :: as, seen, 0, e, hwf, hget => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp [List.find?]
  | a :: as, seen, idx + 1, e, hwf, hget => by
    simp only [List.getElem?_cons_succ] at hget
    have hmem : e ∈ as := List.mem_of_getElem? hget
    have hwf' := hwf
    simp only [linkTargetsDistinctAux, Bool.and_eq_true, decide_eq_true_eq] at hwf'
    have hne : e.targetOff ≠ a.targetOff :=
      linkTargetsDistinctAux_not_mem hwf'.2 (List.mem_cons_self ..) e hmem
    have ha_lt : a.targetOff < 2 ^ 31 := hwf'.1.1.1
    have he_lt : e.targetOff < 2 ^ 31 := (linkTargetsDistinctAux_bound hwf'.2 e hmem).1
    have hbv_ne : (BitVec.ofNat 64 a.targetOff == BitVec.ofNat 64 e.targetOff) = false := by
      cases h : (BitVec.ofNat 64 a.targetOff == BitVec.ofNat 64 e.targetOff)
      · rfl
      · exfalso
        have heq : BitVec.ofNat 64 a.targetOff = BitVec.ofNat 64 e.targetOff := eq_of_beq h
        have hnat : a.targetOff % 2 ^ 64 = e.targetOff % 2 ^ 64 := by
          have := congrArg BitVec.toNat heq
          simpa [BitVec.toNat_ofNat] using this
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
        exact hne hnat.symm
    simp only [List.find?, hbv_ne]
    exact find_linkEntry_unique_aux as (a.targetOff :: seen) idx e hwf'.2 hget

theorem mkLinkEnv_getElem {table : List LinkEntry} {idx : Nat} {e : LinkEntry}
    (hwf : linkTableWellFormed table = true) (hget : table[idx]? = some e) :
    mkLinkEnv table (BitVec.ofNat 64 e.targetOff) = some e.contract := by
  unfold mkLinkEnv
  rw [find_linkEntry_unique_aux table [] idx e hwf hget]

theorem linkTableWellFormed_entry {table : List LinkEntry} {idx : Nat} {e : LinkEntry}
    (hwf : linkTableWellFormed table = true) (hget : table[idx]? = some e) :
    e.targetOff < 2 ^ 31 ∧ e.contract.arity ≤ 4 :=
  linkTargetsDistinctAux_bound hwf e (List.mem_of_getElem? hget)

/-- Concrete callee soundness: executing the callee's exact machine bytes `bytes` under
concrete executor `execFn` satisfies `c : CalleeContract` for EVERY ABI state satisfying
System V AMD64 entry alignment (`rsp0 % 16 = 8`) and `c.precond`, preserving all 6 callee-saved
GPRs, popping the return address (`rsp = rsp0 + 8`), and returning to `retAddr`. -/
def CalleeSound
    (execFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option MemAbiPostState)
    (bytes : List UInt8) (c : CalleeContract) : Prop :=
  ∀ (init : MemAbiInitState) (writable : List MemRange),
    init.rsp0.toNat % 16 = 8 →
    c.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
    ∃ (fuel : Nat) (post : MemAbiPostState),
      execFn bytes writable fuel init = some post ∧
      post.rax = c.specRet init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      (∀ addr : BitVec 64, post.mem addr = c.specMem init.rdi init.rsi init.rdx init.rcx init.mem0 addr) ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr

/-- A callee contract preserves caller memory outside `writable`. -/
def CalleeFramePreserving (c : CalleeContract) : Prop :=
  ∀ a0 a1 a2 a3 mem readable writable,
    c.precond a0 a1 a2 a3 mem readable writable →
    memFramePreserved mem (c.specMem a0 a1 a2 a3 mem) writable

/-- Resource-bounded concrete callee soundness: strengthens `CalleeSound` with machine-checked
callee step/fuel bound (`fuel ≤ c.calleeStepBound ...`) AND peak stack usage bound
(`peakStack ≤ c.calleeStackBytes`) proved directly from execution. -/
def CalleeResourceSound
    (execFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option MemAbiPostState)
    (peakStackFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option Nat)
    (bytes : List UInt8) (c : CalleeContract) : Prop :=
  ∀ (init : MemAbiInitState) (writable : List MemRange),
    init.rsp0.toNat % 16 = 8 →
    c.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
    ∃ (fuel peakStack : Nat) (post : MemAbiPostState),
      fuel ≤ c.calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      peakStack ≤ c.calleeStackBytes ∧
      execFn bytes writable fuel init = some post ∧
      peakStackFn bytes writable fuel init = some peakStack ∧
      post.rax = c.specRet init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      (∀ addr : BitVec 64, post.mem addr = c.specMem init.rdi init.rsi init.rdx init.rcx init.mem0 addr) ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr

/-- Execution-derived peak stack observer for `X86_64Fnv1aSem`: tracks the maximum stack
displacement `Nat.max (st.stack.length * 8 + st.stackAlloc) (rsp0 - st.rsp).toNat` across
every executed machine instruction step. -/
def execFnv1aLoopPeakStack : Nat → List X86_64Fnv1aSem.DecodedFnv1aInstr → Nat → BitVec 64 →
    BitVec 64 → MemState → Nat → Option Nat
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, rsp0, st, peak =>
      let curPeak := Nat.max peak (Nat.max (st.stack.length * 8 + st.stackAlloc) (rsp0 - st.rsp).toNat)
      match X86_64Fnv1aSem.findFnv1aInstr prog pc with
      | none => none
      | some d =>
          match d.instr with
          | .ret =>
              if !st.rspDirty && st.stack.isEmpty && st.stackAlloc == 0 && !st.fault then
                some curPeak
              else none
          | .jcc cc targetPc =>
              match evalCond cc st.flags with
              | none => none
              | some taken =>
                  execFnv1aLoopPeakStack fuel prog (if taken then targetPc else d.nextPc) retAddr rsp0 st curPeak
          | ins =>
              match X86_64Fnv1aSem.execFnv1aInstr st ins with
              | none => none
              | some st' => execFnv1aLoopPeakStack fuel prog d.nextPc retAddr rsp0 st' curPeak

/-- Execution-derived peak stack observer for `fnv1a_hash_u8` (`execFnv1aCallee`). -/
def execFnv1aPeakStack (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  match X86_64Fnv1aSem.decodeFnv1aProgram bytes with
  | none => none
  | some prog =>
      execFnv1aLoopPeakStack fuel prog 0 init.retAddr init.rsp0
        (initMemStateFromAbi [] { init with readable := [(init.rdi, init.rsi)] }) 0

/-- Static check that a decoded `Fnv1aInstr` never writes `.rsp`. -/
def fnv1aInstrNoStack : X86_64Fnv1aSem.Fnv1aInstr → Bool
  | .mov64RI dst _ => dst != .rsp
  | .xor32RR dst _ => dst != .rsp
  | .xor64RR dst _ => dst != .rsp
  | .loadZx8 dst _ => dst != .rsp
  | .imul64RR dst _ => dst != .rsp
  | .inc64R dst => dst != .rsp
  | .test64RR _ _ | .cmp64RR _ _ | .jcc _ _ | .ret => true

def fnv1aProgNoStack (prog : List X86_64Fnv1aSem.DecodedFnv1aInstr) : Bool :=
  prog.all (fun d => fnv1aInstrNoStack d.instr)

private theorem setReg64_preserves_stack_ne_rsp (st : MemState) (r : Reg) (v : BitVec 64)
    (hr : r ≠ .rsp) :
    (setReg64 st r v).rsp = st.rsp ∧
    (setReg64 st r v).stack = st.stack ∧
    (setReg64 st r v).stackAlloc = st.stackAlloc := by
  cases r with
  | rsp => exact absurd rfl hr
  | _ => exact ⟨rfl, rfl, rfl⟩

private theorem readMem8Checked_preserves_stack (st : MemState) (addr : BitVec 64) :
    (readMem8Checked st addr).2.rsp = st.rsp ∧
    (readMem8Checked st addr).2.stack = st.stack ∧
    (readMem8Checked st addr).2.stackAlloc = st.stackAlloc := by
  unfold readMem8Checked
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem execFnv1aInstr_preserves_stack {st st' : MemState} {ins : X86_64Fnv1aSem.Fnv1aInstr}
    (hno : fnv1aInstrNoStack ins = true)
    (hex : X86_64Fnv1aSem.execFnv1aInstr st ins = some st') :
    st'.rsp = st.rsp ∧ st'.stack = st.stack ∧ st'.stackAlloc = st.stackAlloc := by
  cases ins with
  | mov64RI dst _ | xor32RR dst _ | xor64RR dst _ | imul64RR dst _ | inc64R dst =>
      simp only [fnv1aInstrNoStack, bne_iff_ne] at hno
      simp only [X86_64Fnv1aSem.execFnv1aInstr, setReg32, Option.some.injEq] at hex
      subst hex
      simpa using setReg64_preserves_stack_ne_rsp st dst _ hno
  | loadZx8 dst ea =>
      simp only [fnv1aInstrNoStack, bne_iff_ne] at hno
      simp only [X86_64Fnv1aSem.execFnv1aInstr, Option.some.injEq] at hex
      subst hex
      have hsr := setReg64_preserves_stack_ne_rsp
        (readMem8Checked st (evalMemAddr st ea)).2 dst
        (BitVec.zeroExtend 64 (readMem8Checked st (evalMemAddr st ea)).1) hno
      have hrm := readMem8Checked_preserves_stack st (evalMemAddr st ea)
      exact ⟨hsr.1.trans hrm.1, hsr.2.1.trans hrm.2.1, hsr.2.2.trans hrm.2.2⟩
  | test64RR _ _ | cmp64RR _ _ =>
      simp only [X86_64Fnv1aSem.execFnv1aInstr, Option.some.injEq] at hex
      subst hex
      exact ⟨rfl, rfl, rfl⟩
  | jcc _ _ | ret =>
      simp [X86_64Fnv1aSem.execFnv1aInstr] at hex

private theorem findFnv1aInstr_mem {prog : List X86_64Fnv1aSem.DecodedFnv1aInstr} {pc : Nat}
    {d : X86_64Fnv1aSem.DecodedFnv1aInstr}
    (h : X86_64Fnv1aSem.findFnv1aInstr prog pc = some d) : d ∈ prog := by
  induction prog with
  | nil => simp [X86_64Fnv1aSem.findFnv1aInstr] at h
  | cons a rest ih =>
      simp only [X86_64Fnv1aSem.findFnv1aInstr] at h
      split at h
      · injection h with h; subst h; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

private theorem execFnv1aLoopPeakStack_of_noStack :
    ∀ (fuel : Nat) (prog : List X86_64Fnv1aSem.DecodedFnv1aInstr) (pc : Nat) (retAddr rsp0 : BitVec 64)
      (st : MemState) (post : MemAbiPostState),
      fnv1aProgNoStack prog = true →
      st.rsp = rsp0 →
      st.stack = [] →
      st.stackAlloc = 0 →
      X86_64Fnv1aSem.execFnv1aLoop fuel prog pc retAddr st = some post →
      execFnv1aLoopPeakStack fuel prog pc retAddr rsp0 st 0 = some 0
  | 0, _, _, _, _, _, _, _, _, _, _, hex => by simp [X86_64Fnv1aSem.execFnv1aLoop] at hex
  | fuel + 1, prog, pc, retAddr, rsp0, st, post, hno, hrsp, hstk, halloc, hex => by
      have hcur : Nat.max 0 (Nat.max (st.stack.length * 8 + st.stackAlloc) (rsp0 - st.rsp).toNat) = 0 := by
        simp [hrsp, hstk, halloc]
      unfold X86_64Fnv1aSem.execFnv1aLoop at hex
      unfold execFnv1aLoopPeakStack
      dsimp only
      rw [hcur]
      cases hf : X86_64Fnv1aSem.findFnv1aInstr prog pc with
      | none => rw [hf] at hex; cases hex
      | some d =>
          rw [hf] at hex
          dsimp only at hex ⊢
          have hdin : fnv1aInstrNoStack d.instr = true :=
            List.all_eq_true.mp hno d (findFnv1aInstr_mem hf)
          cases hins : d.instr with
          | ret =>
              rw [hins] at hex
              dsimp only at hex ⊢
              split at hex
              · rename_i hcond; simp only [hcond, ↓reduceIte]
              · cases hex
          | jcc cc tgt =>
              rw [hins] at hex
              dsimp only at hex ⊢
              cases hc : evalCond cc st.flags with
              | none => rw [hc] at hex; cases hex
              | some b =>
                  rw [hc] at hex
                  exact execFnv1aLoopPeakStack_of_noStack fuel prog (if b then tgt else d.nextPc)
                    retAddr rsp0 st post hno hrsp hstk halloc hex
          | _ =>
              rw [hins] at hex
              dsimp only at hex ⊢
              rw [← hins] at hex ⊢
              cases hst : X86_64Fnv1aSem.execFnv1aInstr st d.instr with
              | none => rw [hst] at hex; cases hex
              | some st' =>
                  rw [hst] at hex
                  have hps := execFnv1aInstr_preserves_stack hdin hst
                  exact execFnv1aLoopPeakStack_of_noStack fuel prog d.nextPc retAddr rsp0 st' post
                    hno (hps.1.trans hrsp) (hps.2.1.trans hstk) (hps.2.2.trans halloc) hex

private theorem fnv1a_prog_no_stack :
    fnv1aProgNoStack (X86_64Fnv1aSem.fnv1aProgDecoded X86_64Fnv1aSem.fnv1aStdParams) = true := by
  decide

/-- Execution-derived peak stack observer for `X86_64MemEqSem`: tracks maximum `(rsp0 - st.rsp).toNat`
across every executed machine instruction step. -/
def execMemEqLoopPeakStack : Nat → List X86_64MemEqSem.DecodedMemEqInstr → Nat → BitVec 64 →
    BitVec 64 → Avx2State → Nat → Option Nat
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, rsp0, st, peak =>
      let curPeak := Nat.max peak (rsp0 - st.rsp).toNat
      match X86_64MemEqSem.findMemEqInstr prog pc with
      | none => none
      | some d =>
          match d.instr with
          | .ret => if st.fault then none else some curPeak
          | .jcc cc targetPc =>
              match evalCond cc st.flags with
              | none => none
              | some taken =>
                  execMemEqLoopPeakStack fuel prog (if taken then targetPc else d.nextPc) retAddr rsp0 st curPeak
          | ins =>
              match X86_64MemEqSem.execMemEqInstr st ins with
              | none => none
              | some st' => execMemEqLoopPeakStack fuel prog d.nextPc retAddr rsp0 st' curPeak

def memEqInstrNoRsp : X86_64MemEqSem.MemEqInstr → Bool
  | .xor32RR dst _ => dst != .rsp
  | .mov32RI dst _ => dst != .rsp
  | .mov64RI dst _ => dst != .rsp
  | .mov64RR dst _ => dst != .rsp
  | .and64RI dst _ => dst != .rsp
  | .add64RI dst _ => dst != .rsp
  | .sub64RR dst _ => dst != .rsp
  | .shr64CL dst => dst != .rsp
  | .kmovqToR64 dst _ => dst != .rsp
  | .test64RR _ _ | .cmp64RR _ _ | .cmp64RI _ _ | .kmovqFromR64 _ _
  | .evexVmovdqu8Load _ _ _ _ | .evexVpcmpeqbK _ _ _ _ | .jcc _ _ | .vzeroupper | .ret => true

def memEqProgNoRsp (prog : List X86_64MemEqSem.DecodedMemEqInstr) : Bool :=
  prog.all (fun d => memEqInstrNoRsp d.instr)

private theorem setGpr64_rsp_ne (st : Avx2State) (r : Reg) (v : BitVec 64) (hr : r ≠ .rsp) :
    (setGpr64 st r v).rsp = st.rsp := by
  cases r with
  | rsp => exact absurd rfl hr
  | _ => rfl

private theorem execMemEqInstr_preserves_rsp {st st' : Avx2State} {ins : X86_64MemEqSem.MemEqInstr}
    (hno : memEqInstrNoRsp ins = true)
    (hex : X86_64MemEqSem.execMemEqInstr st ins = some st') :
    st'.rsp = st.rsp := by
  cases ins with
  | xor32RR dst _ | mov32RI dst _ | mov64RI dst _ | mov64RR dst _ | and64RI dst _
  | add64RI dst _ | sub64RR dst _ | shr64CL dst | kmovqToR64 dst _ =>
      simp only [memEqInstrNoRsp, bne_iff_ne] at hno
      simp only [X86_64MemEqSem.execMemEqInstr, setGpr32, Option.some.injEq] at hex
      subst hex
      exact setGpr64_rsp_ne st dst _ hno
  | test64RR _ _ | cmp64RR _ _ | cmp64RI _ _ | kmovqFromR64 _ _ | evexVpcmpeqbK _ _ _ _ | vzeroupper =>
      simp only [X86_64MemEqSem.execMemEqInstr, setKreg, Option.some.injEq] at hex
      subst hex; rfl
  | evexVmovdqu8Load dst ea km z =>
      simp only [X86_64MemEqSem.execMemEqInstr] at hex
      cases km <;> dsimp only at hex <;> split at hex <;> simp only [Option.some.injEq] at hex <;>
        (subst hex; rfl)
  | jcc _ _ | ret =>
      simp [X86_64MemEqSem.execMemEqInstr] at hex

private theorem findMemEqInstr_mem {prog : List X86_64MemEqSem.DecodedMemEqInstr} {pc : Nat}
    {d : X86_64MemEqSem.DecodedMemEqInstr}
    (h : X86_64MemEqSem.findMemEqInstr prog pc = some d) : d ∈ prog := by
  induction prog with
  | nil => simp [X86_64MemEqSem.findMemEqInstr] at h
  | cons a rest ih =>
      simp only [X86_64MemEqSem.findMemEqInstr] at h
      split at h
      · injection h with h; subst h; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

private theorem execMemEqLoopPeakStack_of_noRsp :
    ∀ (fuel : Nat) (prog : List X86_64MemEqSem.DecodedMemEqInstr) (pc : Nat) (retAddr rsp0 : BitVec 64)
      (st : Avx2State) (post : Avx2AbiPostState),
      memEqProgNoRsp prog = true →
      st.rsp = rsp0 →
      X86_64MemEqSem.execMemEqLoop fuel prog pc retAddr st = some post →
      execMemEqLoopPeakStack fuel prog pc retAddr rsp0 st 0 = some 0
  | 0, _, _, _, _, _, _, _, _, hex => by simp [X86_64MemEqSem.execMemEqLoop] at hex
  | fuel + 1, prog, pc, retAddr, rsp0, st, post, hno, hrsp, hex => by
      have hcur : Nat.max 0 (rsp0 - st.rsp).toNat = 0 := by simp [hrsp]
      unfold X86_64MemEqSem.execMemEqLoop at hex
      unfold execMemEqLoopPeakStack
      dsimp only
      rw [hcur]
      cases hf : X86_64MemEqSem.findMemEqInstr prog pc with
      | none => rw [hf] at hex; cases hex
      | some d =>
          rw [hf] at hex
          dsimp only at hex ⊢
          have hdin : memEqInstrNoRsp d.instr = true :=
            List.all_eq_true.mp hno d (findMemEqInstr_mem hf)
          cases hins : d.instr with
          | ret =>
              rw [hins] at hex
              dsimp only at hex ⊢
              split at hex
              · cases hex
              · rename_i hnf; simp [hnf]
          | jcc cc tgt =>
              rw [hins] at hex
              dsimp only at hex ⊢
              cases hc : evalCond cc st.flags with
              | none => rw [hc] at hex; cases hex
              | some b =>
                  rw [hc] at hex
                  exact execMemEqLoopPeakStack_of_noRsp fuel prog (if b then tgt else d.nextPc)
                    retAddr rsp0 st post hno hrsp hex
          | _ =>
              rw [hins] at hex
              dsimp only at hex ⊢
              rw [← hins] at hex ⊢
              cases hst : X86_64MemEqSem.execMemEqInstr st d.instr with
              | none => rw [hst] at hex; cases hex
              | some st' =>
                  rw [hst] at hex
                  have hrsp' := execMemEqInstr_preserves_rsp hdin hst
                  exact execMemEqLoopPeakStack_of_noRsp fuel prog d.nextPc retAddr rsp0 st' post
                    hno (hrsp'.trans hrsp) hex

private theorem bytesEq_prog_no_rsp :
    memEqProgNoRsp X86_64MemEqSem.bytesEqProgDecoded = true := by
  decide

/-- Execution-derived peak stack observer for `X86_64CksumSem`: tracks maximum `(rsp0 - st.rsp).toNat`
across every executed machine instruction step. -/
def execCksumLoopPeakStack : Nat → List X86_64CksumSem.DecodedCksumInstr → Nat →
    BitVec 64 → X86_64CksumSem.CksumState → Nat → Option Nat
  | 0, _, _, _, _, _ => none
  | fuel + 1, prog, pc, rsp0, st, peak =>
      if st.fault then none
      else
        let curPeak := Nat.max peak (rsp0 - st.rsp).toNat
        match X86_64CksumSem.findCksumInstr pc prog with
        | none => none
        | some d =>
            match d.instr with
            | .ret => if st.rsp == st.rsp0 then some curPeak else none
            | ins =>
                let (pc', st') := X86_64CksumSem.execCksumInstr d.nextPc st ins
                execCksumLoopPeakStack fuel prog pc' rsp0 st' curPeak

def execCksumPeakStack (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  match X86_64CksumSem.decodeCksumProgram bytes with
  | none => none
  | some prog =>
      execCksumLoopPeakStack fuel prog 0 init.rsp0
        (X86_64CksumSem.initCksumState { init with readable := [(init.rdi, init.rsi)] }) 0

def cksumInstrNoRsp : X86_64CksumSem.CksumInstr → Bool
  | .xor32RR dst _ => dst != .rsp
  | .mov64RR dst _ => dst != .rsp
  | .mov32RR dst _ => dst != .rsp
  | .and64RI8 dst _ => dst != .rsp
  | .add64RI8 dst _ => dst != .rsp
  | .adc64RI8 dst _ => dst != .rsp
  | .adc32RI8 dst _ => dst != .rsp
  | .add64RR dst _ => dst != .rsp
  | .add32RR dst _ => dst != .rsp
  | .or32RR dst _ => dst != .rsp
  | .shr64RI8 dst _ => dst != .rsp
  | .shr32RI8 dst _ => dst != .rsp
  | .shl32RI8 dst _ => dst != .rsp
  | .add64RM dst _ _ _ => dst != .rsp
  | .adc64RM dst _ _ _ => dst != .rsp
  | .movzx32RM16 dst _ _ _ => dst != .rsp
  | .movzx32RM8 dst _ _ _ => dst != .rsp
  | .and32EaxI32 _ | .xor32EaxI32 _ | .cmp64RR _ _ | .jae _ | .jb _ | .ret => true

def cksumProgNoRsp (prog : List X86_64CksumSem.DecodedCksumInstr) : Bool :=
  prog.all (fun d => cksumInstrNoRsp d.instr)

private theorem cksumState_setReg_rsp_ne (st : X86_64CksumSem.CksumState) (r : Reg) (v : BitVec 64)
    (hr : r ≠ .rsp) : (st.setReg r v).rsp = st.rsp := by
  cases r with
  | rsp => exact absurd rfl hr
  | _ => rfl

private theorem execCksumInstr_preserves_rsp (nextPc : Nat) (st : X86_64CksumSem.CksumState)
    (ins : X86_64CksumSem.CksumInstr) (hno : cksumInstrNoRsp ins = true) :
    (X86_64CksumSem.execCksumInstr nextPc st ins).2.rsp = st.rsp := by
  cases ins with
  | xor32RR dst _ | mov64RR dst _ | mov32RR dst _ | and64RI8 dst _
  | add64RI8 dst _ | add64RR dst _ | add32RR dst _ | or32RR dst _
  | shr64RI8 dst _ | shr32RI8 dst _ | shl32RI8 dst _ =>
      simp only [cksumInstrNoRsp, bne_iff_ne] at hno
      simp only [X86_64CksumSem.execCksumInstr, X86_64CksumSem.CksumState.setReg32]
      exact cksumState_setReg_rsp_ne st dst _ hno
  | adc64RI8 dst _ | adc32RI8 dst _ =>
      simp only [cksumInstrNoRsp, bne_iff_ne] at hno
      simp only [X86_64CksumSem.execCksumInstr, X86_64CksumSem.CksumState.setReg32]
      cases st.flags.cf with
      | none => rfl
      | some _ => exact cksumState_setReg_rsp_ne st dst _ hno
  | add64RM dst _ _ _ | movzx32RM16 dst _ _ _ | movzx32RM8 dst _ _ _ =>
      simp only [cksumInstrNoRsp, bne_iff_ne] at hno
      simp only [X86_64CksumSem.execCksumInstr, X86_64CksumSem.CksumState.setReg32]
      split
      · exact cksumState_setReg_rsp_ne st dst _ hno
      · rfl
  | adc64RM dst _ _ _ =>
      simp only [cksumInstrNoRsp, bne_iff_ne] at hno
      simp only [X86_64CksumSem.execCksumInstr]
      cases st.flags.cf with
      | none => rfl
      | some _ =>
          dsimp only
          split
          · exact cksumState_setReg_rsp_ne st dst _ hno
          · rfl
  | and32EaxI32 _ | xor32EaxI32 _ | cmp64RR _ _ | ret =>
      rfl
  | jae _ | jb _ =>
      simp only [X86_64CksumSem.execCksumInstr]
      cases st.flags.cf <;> rfl

private theorem findCksumInstr_mem {prog : List X86_64CksumSem.DecodedCksumInstr} {pc : Nat}
    {d : X86_64CksumSem.DecodedCksumInstr}
    (h : X86_64CksumSem.findCksumInstr pc prog = some d) : d ∈ prog := by
  induction prog with
  | nil => simp [X86_64CksumSem.findCksumInstr] at h
  | cons a rest ih =>
      simp only [X86_64CksumSem.findCksumInstr] at h
      split at h
      · injection h with h; subst h; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

private theorem execCksumLoopPeakStack_of_noRsp :
    ∀ (fuel : Nat) (prog : List X86_64CksumSem.DecodedCksumInstr) (pc : Nat) (rsp0 : BitVec 64)
      (st : X86_64CksumSem.CksumState) (post : MemAbiPostState),
      cksumProgNoRsp prog = true →
      st.rsp = rsp0 →
      X86_64CksumSem.execCksumLoop fuel prog pc st = some post →
      execCksumLoopPeakStack fuel prog pc rsp0 st 0 = some 0
  | 0, _, _, _, _, _, _, _, hex => by simp [X86_64CksumSem.execCksumLoop] at hex
  | fuel + 1, prog, pc, rsp0, st, post, hno, hrsp, hex => by
      have hcur : Nat.max 0 (rsp0 - st.rsp).toNat = 0 := by simp [hrsp]
      unfold X86_64CksumSem.execCksumLoop at hex
      unfold execCksumLoopPeakStack
      by_cases hflt : st.fault = true
      · simp [hflt] at hex
      · simp only [hflt, Bool.false_eq_true, ↓reduceIte] at hex ⊢
        rw [hcur]
        cases hf : X86_64CksumSem.findCksumInstr pc prog with
        | none => rw [hf] at hex; cases hex
        | some d =>
            rw [hf] at hex
            dsimp only at hex ⊢
            have hdin : cksumInstrNoRsp d.instr = true :=
              List.all_eq_true.mp hno d (findCksumInstr_mem hf)
            cases hins : d.instr with
            | ret =>
                rw [hins] at hex
                dsimp only at hex ⊢
                split at hex
                · rename_i hcond; simp only [hcond, ↓reduceIte]
                · cases hex
            | _ =>
                rw [hins] at hex
                dsimp only at hex ⊢
                rw [← hins] at hex ⊢
                have hrsp' := execCksumInstr_preserves_rsp d.nextPc st d.instr hdin
                exact execCksumLoopPeakStack_of_noRsp fuel prog
                  (X86_64CksumSem.execCksumInstr d.nextPc st d.instr).1 rsp0
                  (X86_64CksumSem.execCksumInstr d.nextPc st d.instr).2 post
                  hno (hrsp'.trans hrsp) hex

private theorem rfc1071_prog_no_rsp :
    cksumProgNoRsp X86_64CksumSem.rfc1071DecodedProg = true := by
  decide

/-- Execution-derived peak stack observer for `X86_64RespIndexSem`: tracks maximum `(rsp0 - st.rsp).toNat`
across every executed machine instruction step. -/
def execRespIndexLoopPeakStack : Nat → List X86_64RespIndexSem.DecodedRespIndexInstr → Nat →
    BitVec 64 → BitVec 64 → Avx2State → Nat → Option Nat
  | 0, _, _, _, _, _, _ => none
  | fuel + 1, prog, pc, retAddr, rsp0, st, peak =>
      let curPeak := Nat.max peak (rsp0 - st.rsp).toNat
      match X86_64RespIndexSem.findRespIndexInstr prog pc with
      | none => none
      | some d =>
          match d.instr with
          | .ret => if st.fault then none else some curPeak
          | .jcc cc targetPc =>
              match evalCond cc st.flags with
              | none => none
              | some taken =>
                  execRespIndexLoopPeakStack fuel prog (if taken then targetPc else d.nextPc) retAddr rsp0 st curPeak
          | ins =>
              match X86_64RespIndexSem.execRespIndexInstr st ins with
              | none => none
              | some st' => execRespIndexLoopPeakStack fuel prog d.nextPc retAddr rsp0 st' curPeak

def respIndexInstrNoRsp : X86_64RespIndexSem.RespIndexInstr → Bool
  | .xor32RR dst _ => dst != .rsp
  | .mov32RI dst _ => dst != .rsp
  | .mov64RI dst _ => dst != .rsp
  | .mov64RR dst _ => dst != .rsp
  | .and64RI dst _ => dst != .rsp
  | .add64RR dst _ => dst != .rsp
  | .add64RI dst _ => dst != .rsp
  | .sub64RR dst _ => dst != .rsp
  | .inc64R dst => dst != .rsp
  | .tzcnt64 dst _ => dst != .rsp
  | .blsr64 dst _ => dst != .rsp
  | .shrx64 dst _ _ => dst != .rsp
  | .kmovqToR64 dst _ => dst != .rsp
  | .test64RR _ _ | .cmp64RR _ _ | .store64 _ _ | .kmovqFromR64 _ _
  | .evexVpbroadcastbGpr _ _ | .evexVmovdqu8Load _ _ _ _ | .evexVpcmpeqbK _ _ _ _
  | .jcc _ _ | .vzeroupper | .ret => true

def respIndexProgNoRsp (prog : List X86_64RespIndexSem.DecodedRespIndexInstr) : Bool :=
  prog.all (fun d => respIndexInstrNoRsp d.instr)

private theorem execRespIndexInstr_preserves_rsp {st st' : Avx2State} {ins : X86_64RespIndexSem.RespIndexInstr}
    (hno : respIndexInstrNoRsp ins = true)
    (hex : X86_64RespIndexSem.execRespIndexInstr st ins = some st') :
    st'.rsp = st.rsp := by
  cases ins with
  | xor32RR dst _ | mov32RI dst _ | mov64RI dst _ | mov64RR dst _ | and64RI dst _
  | add64RR dst _ | add64RI dst _ | sub64RR dst _ | inc64R dst | tzcnt64 dst _
  | blsr64 dst _ | shrx64 dst _ _ | kmovqToR64 dst _ =>
      simp only [respIndexInstrNoRsp, bne_iff_ne] at hno
      simp only [X86_64RespIndexSem.execRespIndexInstr, setGpr32, Option.some.injEq] at hex
      subst hex
      exact setGpr64_rsp_ne st dst _ hno
  | test64RR _ _ | cmp64RR _ _ | store64 _ _ | kmovqFromR64 _ _ | evexVpbroadcastbGpr _ _
  | evexVpcmpeqbK _ _ _ _ | vzeroupper =>
      simp only [X86_64RespIndexSem.execRespIndexInstr, setKreg, setZmm, Option.some.injEq] at hex
      subst hex; rfl
  | evexVmovdqu8Load dst ea km z =>
      simp only [X86_64RespIndexSem.execRespIndexInstr] at hex
      cases km <;> dsimp only at hex <;> split at hex <;> simp only [Option.some.injEq] at hex <;>
        (subst hex; rfl)
  | jcc _ _ | ret =>
      simp [X86_64RespIndexSem.execRespIndexInstr] at hex

private theorem findRespIndexInstr_mem {prog : List X86_64RespIndexSem.DecodedRespIndexInstr} {pc : Nat}
    {d : X86_64RespIndexSem.DecodedRespIndexInstr}
    (h : X86_64RespIndexSem.findRespIndexInstr prog pc = some d) : d ∈ prog := by
  induction prog with
  | nil => simp [X86_64RespIndexSem.findRespIndexInstr] at h
  | cons a rest ih =>
      simp only [X86_64RespIndexSem.findRespIndexInstr] at h
      split at h
      · injection h with h; subst h; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

private theorem execRespIndexLoopPeakStack_of_noRsp :
    ∀ (fuel : Nat) (prog : List X86_64RespIndexSem.DecodedRespIndexInstr) (pc : Nat) (retAddr rsp0 : BitVec 64)
      (st : Avx2State) (post : Avx2AbiPostState),
      respIndexProgNoRsp prog = true →
      st.rsp = rsp0 →
      X86_64RespIndexSem.execRespIndexLoop fuel prog pc retAddr st = some post →
      execRespIndexLoopPeakStack fuel prog pc retAddr rsp0 st 0 = some 0
  | 0, _, _, _, _, _, _, _, _, hex => by simp [X86_64RespIndexSem.execRespIndexLoop] at hex
  | fuel + 1, prog, pc, retAddr, rsp0, st, post, hno, hrsp, hex => by
      have hcur : Nat.max 0 (rsp0 - st.rsp).toNat = 0 := by simp [hrsp]
      unfold X86_64RespIndexSem.execRespIndexLoop at hex
      unfold execRespIndexLoopPeakStack
      dsimp only
      rw [hcur]
      cases hf : X86_64RespIndexSem.findRespIndexInstr prog pc with
      | none => rw [hf] at hex; cases hex
      | some d =>
          rw [hf] at hex
          dsimp only at hex ⊢
          have hdin : respIndexInstrNoRsp d.instr = true :=
            List.all_eq_true.mp hno d (findRespIndexInstr_mem hf)
          cases hins : d.instr with
          | ret =>
              rw [hins] at hex
              dsimp only at hex ⊢
              split at hex
              · cases hex
              · rename_i hnf; simp [hnf]
          | jcc cc tgt =>
              rw [hins] at hex
              dsimp only at hex ⊢
              cases hc : evalCond cc st.flags with
              | none => rw [hc] at hex; cases hex
              | some b =>
                  rw [hc] at hex
                  exact execRespIndexLoopPeakStack_of_noRsp fuel prog (if b then tgt else d.nextPc)
                    retAddr rsp0 st post hno hrsp hex
          | _ =>
              rw [hins] at hex
              dsimp only at hex ⊢
              rw [← hins] at hex ⊢
              cases hst : X86_64RespIndexSem.execRespIndexInstr st d.instr with
              | none => rw [hst] at hex; cases hex
              | some st' =>
                  rw [hst] at hex
                  have hrsp' := execRespIndexInstr_preserves_rsp hdin hst
                  exact execRespIndexLoopPeakStack_of_noRsp fuel prog d.nextPc retAddr rsp0 st' post
                    hno (hrsp'.trans hrsp) hex

private theorem respIndex_prog_no_rsp :
    respIndexProgNoRsp (X86_64RespIndexSem.respIndexProgDecoded X86_64RespIndexSem.respIndexLfParams) = true := by
  decide

private theorem extractLsb'_0_256_append (hi lo : BitVec 256) :
    BitVec.extractLsb' 0 256 (hi ++ lo) = lo := by
  apply BitVec.eq_of_getElem_eq
  intro i hiLt
  rw [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
  simp [hiLt]

private theorem extractLsb'_256_256_append (hi lo : BitVec 256) :
    BitVec.extractLsb' 256 256 (hi ++ lo) = hi := by
  apply BitVec.eq_of_getElem_eq
  intro i hiLt
  rw [BitVec.getElem_extractLsb', BitVec.getLsbD_append]
  have hnot : ¬ (256 + i < 256) := by omega
  simp [hnot, BitVec.getLsbD_eq_getElem hiLt]

/-- Canonical raw `.text` BLAKE3 digests of our 4 independently proved leaf kernels. -/
def fnv1aHashU8DefaultHash      : String := "4aff7e77c88a4e9775a1dee5b0f42f2211a6bebdbf502f668df13ca25c708858"
def bytesEqAvx512DefaultHash    : String := "1686a304de07f40a0ec2e736d7f3aeb2642c7791875d5e1671c5d4d89e23f8f8"
def rfc1071CksumU8DefaultHash   : String := "19d7c52c719b4bbbb35eff4f45f5c3dd0becddec8ef57a212317e7df048f63d6"
def respIndexLfAvx512DefaultHash : String := "1d823bea0ade3006df3d14677a16b532aabc415bcf5746f5aea131cf417a1320"

/-- 1. Exported contract for `fnv1a_hash_u8` (47 B x86_64, read-only, 0 callee stack). -/
def fnv1aHashU8Contract (fnHash : String := fnv1aHashU8DefaultHash) : CalleeContract where
  fnHash := fnHash
  arity := 2
  precond := fun rdi rsi _ _ _ readable _ =>
    rsi.toNat < 2 ^ 62 ∧ spanAuthorized rdi rsi readable
  specRet := fun rdi rsi _ _ mem =>
    X86_64Fnv1aSem.fnv1aFold mem rdi X86_64Fnv1aSem.fnv1aOffsetBasis X86_64Fnv1aSem.fnv1aPrime rsi.toNat
  specMem := fun _ _ _ _ mem => mem
  calleeStackBytes := 0
  calleeFuel := X86_64Fnv1aSem.fnv1aLinearFuel
  arity_ok := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 _ _
    rw [h0 (by omega), h1 (by omega)]
    exact ⟨Iff.rfl, rfl, rfl⟩
  entryPre := some { readableSlices := [(0, 1, 2 ^ 62 - 1)] }
  entryPre_sound := by
    intro pre a0 a1 a2 a3 mem r w heq hsat
    injection heq with hpre; subst hpre
    have hs := hsat.2.2.1 (0, 1, 2 ^ 62 - 1) (List.mem_cons_self ..)
    simp only [argAt4] at hs
    exact ⟨by omega, spanInRanges_to_spanAuthorized hs.2.2⟩
  readOnly := true
  readOnly_sound := fun _ _ _ _ _ _ => rfl
  calleeStepBound := fun _ rsi _ _ _ => X86_64Fnv1aSem.fnv1aLinearFuel rsi.toNat
  calleeStepBound_arity_ok := fun _ _ _ _ _ _ _ _ _ _ h1 _ _ => by rw [h1 (by omega)]

/-- Narrowed-view executor wrapper for `fnv1a_hash_u8`: authorizes ONLY the callee's own
subspan `[(init.rdi, init.rsi)]` (which `spanAuthorized` proves is a subset of caller `readable`). -/
def execFnv1aCallee (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  X86_64Fnv1aSem.execFnv1aAbi bytes [] fuel { init with readable := [(init.rdi, init.rsi)] }

/-- Resource-bounded soundness of `fnv1a_hash_u8`: proves exact fuel `fnv1aLinearFuel rsi.toNat`
AND execution-derived `0` bytes peak stack usage (`execFnv1aPeakStack`). -/
theorem fnv1a_hash_u8_resource_sound (fnHash : String := fnv1aHashU8DefaultHash) :
    CalleeResourceSound execFnv1aCallee execFnv1aPeakStack
      X86_64Fnv1aSem.fnv1aHashU8Bytes (fnv1aHashU8Contract fnHash) := by
  intro init writable _halign hpre
  rcases hpre with ⟨hn, hwrap, _⟩
  let init' : MemAbiInitState := { init with readable := [(init.rdi, init.rsi)] }
  have hfnvPre : X86_64Fnv1aSem.fnv1aPrecond init' init.rsi := ⟨rfl, hn, rfl, hwrap⟩
  rcases X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines init' init.rsi hfnvPre with
    ⟨post, hex, hrax, hmem, _, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  have hspec : (evalMemProgramUnbounded X86_64Fnv1aSem.fnv1aNobleProg
      [init'.rdi, init'.rsi, init'.rdx, init'.rcx, init'.r8_0, init'.r9_0] init'.mem0).retVal =
      X86_64Fnv1aSem.fnv1aFold init.mem0 init.rdi X86_64Fnv1aSem.fnv1aOffsetBasis
        X86_64Fnv1aSem.fnv1aPrime init.rsi.toNat := by
    have h := X86_64Fnv1aSem.extractFnv1aProg_sound
      X86_64Fnv1aSem.extractFnv1aProg_fnv1aNobleProg
      init'.rdi init'.rsi [init'.rdx, init'.rcx, init'.r8_0, init'.r9_0] init'.mem0 hn
    exact h.1
  have hpeak : execFnv1aPeakStack X86_64Fnv1aSem.fnv1aHashU8Bytes writable
      (X86_64Fnv1aSem.fnv1aLinearFuel init.rsi.toNat) init = some 0 := by
    unfold execFnv1aPeakStack X86_64Fnv1aSem.fnv1aHashU8Bytes
    have hdec := X86_64Fnv1aSem.decodeFnv1aProgram_buildFnv1aBytes X86_64Fnv1aSem.fnv1aStdParams
    have hexLoop : X86_64Fnv1aSem.execFnv1aLoop (X86_64Fnv1aSem.fnv1aLinearFuel init.rsi.toNat)
        (X86_64Fnv1aSem.fnv1aProgDecoded X86_64Fnv1aSem.fnv1aStdParams) 0 init.retAddr
        (initMemStateFromAbi [] init') = some post := by
      simpa [X86_64Fnv1aSem.execFnv1aAbi, X86_64Fnv1aSem.fnv1aHashU8Bytes, hdec, init'] using hex
    rw [hdec]
    exact execFnv1aLoopPeakStack_of_noStack _ _ _ _ _ _ post fnv1a_prog_no_stack rfl rfl rfl hexLoop
  refine ⟨X86_64Fnv1aSem.fnv1aLinearFuel init.rsi.toNat, 0, post, Nat.le_refl _, Nat.le_refl _,
    hex, hpeak, ?_, ?_, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  · simpa [fnv1aHashU8Contract] using hrax.trans hspec
  · intro addr; simp [fnv1aHashU8Contract, hmem, init']

/-- One-shot adapter theorem: `X86_64Fnv1aSem.fnv1a_hash_u8_unbounded_refines` proves
`fnv1aHashU8Bytes` satisfies `CalleeSound execFnv1aCallee fnv1aHashU8Bytes (fnv1aHashU8Contract h)`! -/
theorem fnv1a_hash_u8_callee_sound (fnHash : String := fnv1aHashU8DefaultHash) :
    CalleeSound execFnv1aCallee X86_64Fnv1aSem.fnv1aHashU8Bytes (fnv1aHashU8Contract fnHash) := by
  intro init writable halign hpre
  rcases fnv1a_hash_u8_resource_sound fnHash init writable halign hpre with
    ⟨fuel, _, post, _, _, hex, _, rest⟩
  exact ⟨fuel, post, hex, rest⟩

theorem fnv1a_frame_preserving (fnHash : String := fnv1aHashU8DefaultHash) :
    CalleeFramePreserving (fnv1aHashU8Contract fnHash) := by
  intro _ _ _ _ m _ _ _
  exact memFramePreserved_refl m _

/-- 2. Exported contract for `bytes_eq_avx512` (134 B AVX-512BW, read-only, 0 callee stack). -/
def bytesEqAvx512Contract (fnHash : String := bytesEqAvx512DefaultHash) : CalleeContract where
  fnHash := fnHash
  arity := 3
  precond := fun rdi rsi rdx _ _ readable _ =>
    rdx.toNat < 2 ^ 62 ∧ spanAuthorized rdi rdx readable ∧ spanAuthorized rsi rdx readable
  specRet := fun rdi rsi rdx _ mem =>
    if X86_64MemEqSem.specBytesEq mem rdi rsi rdx.toNat then 1#64 else 0#64
  specMem := fun _ _ _ _ mem => mem
  calleeStackBytes := 0
  calleeFuel := X86_64MemEqSem.bytesEqLinearFuel
  arity_ok := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 h2 _
    rw [h0 (by omega), h1 (by omega), h2 (by omega)]
    exact ⟨Iff.rfl, rfl, rfl⟩
  entryPre := some { readableSlices := [(0, 2, 2 ^ 62 - 1), (1, 2, 2 ^ 62 - 1)] }
  entryPre_sound := by
    intro pre a0 a1 a2 a3 mem r w heq hsat
    injection heq with hpre; subst hpre
    have hs0 := hsat.2.2.1 (0, 2, 2 ^ 62 - 1) (List.mem_cons_self ..)
    have hs1 := hsat.2.2.1 (1, 2, 2 ^ 62 - 1) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [argAt4] at hs0 hs1
    exact ⟨by omega, spanInRanges_to_spanAuthorized hs0.2.2, spanInRanges_to_spanAuthorized hs1.2.2⟩
  readOnly := true
  readOnly_sound := fun _ _ _ _ _ _ => rfl
  calleeStepBound := fun _ _ rdx _ _ => X86_64MemEqSem.bytesEqLinearFuel rdx.toNat
  calleeStepBound_arity_ok := fun _ _ _ _ _ _ _ _ _ _ _ h2 _ => by rw [h2 (by omega)]

private def liftAvx2PostToMemPost (p : Avx2AbiPostState) : MemAbiPostState :=
  { rax := p.rax, rbx := p.rbx, rbp := p.rbp, r12 := p.r12, r13 := p.r13,
    r14 := p.r14, r15 := p.r15, rsp := p.rsp, retPc := p.retPc,
    flags := { zf := none, sf := none, of := none, cf := none }, mem := p.mem }

/-- Narrowed-view AVX-512BW executor wrapper for `bytes_eq_avx512` parameterized by ARBITRARY
incoming vector and opmask register state `(ymmInit, zmmHiInit, kInit)`. -/
def execBytesEqCalleeWithVec
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)
    (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  let init' : Avx2AbiInitState :=
    { base := { init with readable := [(init.rdi, init.rdx), (init.rsi, init.rdx)] },
      ymmInit := ymmInit,
      zmmHiInit := zmmHiInit,
      kInit := kInit }
  (X86_64MemEqSem.execMemEqAbi bytes writable fuel init').map liftAvx2PostToMemPost

/-- Default zero-vector specialization of `execBytesEqCalleeWithVec` (all soundness theorems below
are proved universally over ALL `(ymmInit, zmmHiInit, kInit)` via `*_any_vec`). -/
def execBytesEqCallee (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  execBytesEqCalleeWithVec (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64) bytes writable fuel init

/-- Execution-derived peak stack observer for `bytes_eq_avx512` from arbitrary `(ymmInit, zmmHiInit, kInit)`. -/
def execBytesEqPeakStackWithVec
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)
    (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  let init' : Avx2AbiInitState :=
    { base := { init with readable := [(init.rdi, init.rdx), (init.rsi, init.rdx)] },
      ymmInit := ymmInit,
      zmmHiInit := zmmHiInit,
      kInit := kInit }
  match X86_64MemEqSem.decodeMemEqProgram bytes with
  | none => none
  | some prog =>
      execMemEqLoopPeakStack fuel prog 0 init.retAddr init.rsp0 (initAvx2StateFromAbi writable init') 0

def execBytesEqPeakStack (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  execBytesEqPeakStackWithVec (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64) bytes writable fuel init

/-- Universal resource-bounded soundness of `bytes_eq_avx512` from **ANY** incoming vector and
opmask register state `(ymmInit, zmmHiInit, kInit)`, with execution-derived peak stack observer
`execBytesEqPeakStackWithVec`. -/
theorem bytes_eq_avx512_resource_sound_any_vec (fnHash : String := bytesEqAvx512DefaultHash)
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :
    CalleeResourceSound (execBytesEqCalleeWithVec ymmInit zmmHiInit kInit)
      (execBytesEqPeakStackWithVec ymmInit zmmHiInit kInit)
      X86_64MemEqSem.bytesEqAvx512Bytes (bytesEqAvx512Contract fnHash) := by
  intro init writable _halign hpre
  rcases hpre with ⟨hn, ⟨hwrapA, _⟩, ⟨hwrapB, _⟩⟩
  let init' : Avx2AbiInitState :=
    { base := { init with readable := [(init.rdi, init.rdx), (init.rsi, init.rdx)] },
      ymmInit := ymmInit,
      zmmHiInit := zmmHiInit,
      kInit := kInit }
  have hrdx_eq : init'.base.rdx = BitVec.ofNat 64 init.rdx.toNat := by
    simp [init', BitVec.ofNat_toNat]
  have hwrapA' : noWrapB (init.rdi, BitVec.ofNat 64 init.rdx.toNat) = true := by
    simpa [BitVec.ofNat_toNat] using hwrapA
  have hwrapB' : noWrapB (init.rsi, BitVec.ofNat 64 init.rdx.toNat) = true := by
    simpa [BitVec.ofNat_toNat] using hwrapB
  have ha_r : (init.rdi, BitVec.ofNat 64 init.rdx.toNat) ∈ init'.base.readable := by
    simp [init', BitVec.ofNat_toNat]
  have hb_r : (init.rsi, BitVec.ofNat 64 init.rdx.toNat) ∈ init'.base.readable := by
    simp [init', BitVec.ofNat_toNat]
  rcases X86_64MemEqSem.bytes_eq_avx512_unbounded_refines
      (X86_64MemEqSem.bytesEqNobleProg 0) (X86_64MemEqSem.extractBytesEqProg_bytesEqNobleProg 0)
      init.rdi init.rsi init.rdx.toNat hn writable (X86_64MemEqSem.bytesEqLinearFuel init.rdx.toNat)
      (Nat.le_refl _) init' rfl rfl hrdx_eq hwrapA' hwrapB' ha_r hb_r with
    ⟨post, hex, _, hrax, _, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  have hexCallee : execBytesEqCalleeWithVec ymmInit zmmHiInit kInit X86_64MemEqSem.bytesEqAvx512Bytes writable
      (X86_64MemEqSem.bytesEqLinearFuel init.rdx.toNat) init = some (liftAvx2PostToMemPost post) := by
    unfold execBytesEqCalleeWithVec; dsimp only; rw [hex]; rfl
  have hpeak : execBytesEqPeakStackWithVec ymmInit zmmHiInit kInit X86_64MemEqSem.bytesEqAvx512Bytes writable
      (X86_64MemEqSem.bytesEqLinearFuel init.rdx.toNat) init = some 0 := by
    unfold execBytesEqPeakStackWithVec
    have hdec := X86_64MemEqSem.decodeMemEqProgram_bytesEqAvx512Bytes
    have hexLoop : X86_64MemEqSem.execMemEqLoop (X86_64MemEqSem.bytesEqLinearFuel init.rdx.toNat)
        X86_64MemEqSem.bytesEqProgDecoded 0 init.retAddr (initAvx2StateFromAbi writable init') = some post := by
      simpa [X86_64MemEqSem.execMemEqAbi, hdec, init'] using hex
    dsimp only
    rw [hdec]
    exact execMemEqLoopPeakStack_of_noRsp _ _ _ _ _ _ post bytesEq_prog_no_rsp rfl hexLoop
  refine ⟨X86_64MemEqSem.bytesEqLinearFuel init.rdx.toNat, 0, liftAvx2PostToMemPost post,
    Nat.le_refl _, Nat.le_refl _, hexCallee, hpeak,
    ?_, ?_, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  · simpa [liftAvx2PostToMemPost, bytesEqAvx512Contract, init'] using hrax
  · intro addr; simp [liftAvx2PostToMemPost, bytesEqAvx512Contract, hmem, init']

/-- Universal `CalleeSound` of `bytes_eq_avx512` from **ANY** incoming vector and opmask state
`(ymmInit, zmmHiInit, kInit)`. -/
theorem bytes_eq_avx512_callee_sound_any_vec (fnHash : String := bytesEqAvx512DefaultHash)
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :
    CalleeSound (execBytesEqCalleeWithVec ymmInit zmmHiInit kInit)
      X86_64MemEqSem.bytesEqAvx512Bytes (bytesEqAvx512Contract fnHash) := by
  intro init writable halign hpre
  rcases bytes_eq_avx512_resource_sound_any_vec fnHash ymmInit zmmHiInit kInit init writable halign hpre with
    ⟨fuel, _, post, _, _, hex, _, rest⟩
  exact ⟨fuel, post, hex, rest⟩

theorem bytes_eq_avx512_resource_sound (fnHash : String := bytesEqAvx512DefaultHash) :
    CalleeResourceSound execBytesEqCallee execBytesEqPeakStack
      X86_64MemEqSem.bytesEqAvx512Bytes (bytesEqAvx512Contract fnHash) :=
  bytes_eq_avx512_resource_sound_any_vec fnHash (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)

/-- One-shot adapter theorem: `X86_64MemEqSem.bytes_eq_avx512_unbounded_refines` proves
`bytesEqAvx512Bytes` satisfies `CalleeSound execBytesEqCallee bytesEqAvx512Bytes (bytesEqAvx512Contract h)`! -/
theorem bytes_eq_avx512_callee_sound (fnHash : String := bytesEqAvx512DefaultHash) :
    CalleeSound execBytesEqCallee X86_64MemEqSem.bytesEqAvx512Bytes (bytesEqAvx512Contract fnHash) :=
  bytes_eq_avx512_callee_sound_any_vec fnHash (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)

theorem bytesEq_frame_preserving (fnHash : String := bytesEqAvx512DefaultHash) :
    CalleeFramePreserving (bytesEqAvx512Contract fnHash) := by
  intro _ _ _ _ m _ _ _
  exact memFramePreserved_refl m _

/-- 3. Exported contract for `rfc1071_cksum_u8` (215 B x86_64, read-only, 0 callee stack). -/
def rfc1071CksumU8Contract (fnHash : String := rfc1071CksumU8DefaultHash) : CalleeContract where
  fnHash := fnHash
  arity := 3
  precond := fun rdi rsi rdx _ _ readable _ =>
    rsi.toNat < 2 ^ 30 ∧ rdx.toNat < 2 ^ 32 ∧ spanAuthorized rdi rsi readable
  specRet := fun rdi rsi rdx _ mem =>
    X86_64CksumSem.specRfc1071CksumBv mem rdi rsi.toNat rdx.toNat
  specMem := fun _ _ _ _ mem => mem
  calleeStackBytes := 0
  calleeFuel := X86_64CksumSem.rfc1071LinearFuel
  arity_ok := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 h2 _
    rw [h0 (by omega), h1 (by omega), h2 (by omega)]
    exact ⟨Iff.rfl, rfl, rfl⟩
  entryPre := some { readableSlices := [(0, 1, 2 ^ 30 - 1)], argBounds := [(2, 0, 2 ^ 32 - 1)] }
  entryPre_sound := by
    intro pre a0 a1 a2 a3 mem r w heq hsat
    injection heq with hpre; subst hpre
    have hs := hsat.2.2.1 (0, 1, 2 ^ 30 - 1) (List.mem_cons_self ..)
    have hb := hsat.2.2.2.2 (2, 0, 2 ^ 32 - 1) (List.mem_cons_self ..)
    simp only [argAt4] at hs hb
    exact ⟨by omega, by omega, spanInRanges_to_spanAuthorized hs.2.2⟩
  readOnly := true
  readOnly_sound := fun _ _ _ _ _ _ => rfl
  calleeStepBound := fun _ rsi _ _ _ => X86_64CksumSem.rfc1071LinearFuel rsi.toNat
  calleeStepBound_arity_ok := fun _ _ _ _ _ _ _ _ _ _ h1 _ _ => by rw [h1 (by omega)]

def execCksumCallee (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  X86_64CksumSem.execCksumAbi bytes fuel { init with readable := [(init.rdi, init.rsi)] }

theorem rfc1071_cksum_u8_resource_sound (fnHash : String := rfc1071CksumU8DefaultHash) :
    CalleeResourceSound execCksumCallee execCksumPeakStack
      X86_64CksumSem.rfc1071CksumBytes (rfc1071CksumU8Contract fnHash) := by
  intro init writable _halign hpre
  rcases hpre with ⟨hn, hsum, hwrap, _⟩
  let init' : MemAbiInitState := { init with readable := [(init.rdi, init.rsi)] }
  have hckPre : X86_64CksumSem.rfc1071Precond init' init.rsi init.rdx :=
    ⟨rfl, rfl, hn, hsum, rfl, hwrap⟩
  rcases X86_64CksumSem.rfc1071_cksum_u8_unbounded_spec init' init.rsi init.rdx hckPre with
    ⟨post, hex, hrax, _, hmem, _, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  have hpeak : execCksumPeakStack X86_64CksumSem.rfc1071CksumBytes writable
      (X86_64CksumSem.rfc1071LinearFuel init.rsi.toNat) init = some 0 := by
    unfold execCksumPeakStack
    have hdec := X86_64CksumSem.decodeCksumProgram_rfc1071CksumBytes
    have hexLoop : X86_64CksumSem.execCksumLoop (X86_64CksumSem.rfc1071LinearFuel init.rsi.toNat)
        X86_64CksumSem.rfc1071DecodedProg 0 (X86_64CksumSem.initCksumState init') = some post := by
      simpa [X86_64CksumSem.execCksumAbi, hdec, init'] using hex
    rw [hdec]
    exact execCksumLoopPeakStack_of_noRsp _ _ _ _ _ post rfc1071_prog_no_rsp rfl hexLoop
  refine ⟨X86_64CksumSem.rfc1071LinearFuel init.rsi.toNat, 0, post, Nat.le_refl _, Nat.le_refl _,
    hex, hpeak, ?_, ?_, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  · simpa [rfc1071CksumU8Contract, init'] using hrax
  · intro addr; simp [rfc1071CksumU8Contract, hmem, init']

/-- One-shot adapter theorem: `X86_64CksumSem.rfc1071_cksum_u8_unbounded_spec` proves
`rfc1071CksumBytes` satisfies `CalleeSound execCksumCallee rfc1071CksumBytes (rfc1071CksumU8Contract h)`! -/
theorem rfc1071_cksum_u8_callee_sound (fnHash : String := rfc1071CksumU8DefaultHash) :
    CalleeSound execCksumCallee X86_64CksumSem.rfc1071CksumBytes (rfc1071CksumU8Contract fnHash) := by
  intro init writable halign hpre
  rcases rfc1071_cksum_u8_resource_sound fnHash init writable halign hpre with
    ⟨fuel, _, post, _, _, hex, _, rest⟩
  exact ⟨fuel, post, hex, rest⟩

theorem rfc1071_frame_preserving (fnHash : String := rfc1071CksumU8DefaultHash) :
    CalleeFramePreserving (rfc1071CksumU8Contract fnHash) := by
  intro _ _ _ _ m _ _ _
  exact memFramePreserved_refl m _

/-- 4. Exported contract for `resp_index_lf_avx512` (191 B AVX-512BW+BMI1/BMI2, 0 callee stack). -/
def respIndexLfAvx512Contract (fnHash : String := respIndexLfAvx512DefaultHash) : CalleeContract where
  fnHash := fnHash
  arity := 4
  precond := fun rdi rsi rdx rcx _ readable writable =>
    rdx.toNat < 2 ^ 62 ∧
    rcx.toNat < 2 ^ 59 ∧
    spanAuthorized rdi rdx readable ∧
    noWrapB (rsi, rcx <<< 3#64) = true ∧
    rangesDisjointB (rdi, rdx) (rsi, rcx <<< 3#64) = true ∧
    (rsi, rcx <<< 3#64) ∈ writable
  specRet := fun rdi _ rdx rcx mem =>
    BitVec.ofNat 64 (Nat.min (X86_64RespIndexSem.specIndexByte mem rdi rdx.toNat 0x0A#8).length rcx.toNat)
  specMem := fun rdi rsi rdx rcx mem =>
    X86_64RespIndexSem.specRespIndexMem mem rdi rsi rdx.toNat rcx.toNat 0x0A#8
  calleeStackBytes := 0
  calleeFuel := X86_64RespIndexSem.respIndexLinearFuel
  arity_ok := by
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 h2 h3
    rw [h0 (by omega), h1 (by omega), h2 (by omega), h3 (by omega)]
    exact ⟨Iff.rfl, rfl, rfl⟩
  calleeStepBound := fun _ _ rdx _ _ => X86_64RespIndexSem.respIndexLinearFuel rdx.toNat
  calleeStepBound_arity_ok := fun _ _ _ _ _ _ _ _ _ _ _ h2 _ => by rw [h2 (by omega)]

/-- Narrowed-view AVX-512BW+BMI executor wrapper for `resp_index_lf_avx512` parameterized by
ARBITRARY incoming vector and opmask register state `(ymmInit, zmmHiInit, kInit)`. -/
def execRespIndexCalleeWithVec
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)
    (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  let init' : Avx2AbiInitState :=
    { base := { init with readable := [(init.rdi, init.rdx)] },
      ymmInit := ymmInit,
      zmmHiInit := zmmHiInit,
      kInit := kInit }
  (X86_64RespIndexSem.execRespIndexAbi bytes [(init.rsi, init.rcx <<< 3#64)] fuel init').map
    liftAvx2PostToMemPost

/-- Default zero-vector specialization of `execRespIndexCalleeWithVec` (all soundness theorems below
are proved universally over ALL `(ymmInit, zmmHiInit, kInit)` via `*_any_vec`). -/
def execRespIndexCallee (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  execRespIndexCalleeWithVec (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64) bytes writable fuel init

/-- Execution-derived peak stack observer for `resp_index_lf_avx512` from arbitrary `(ymmInit, zmmHiInit, kInit)`. -/
def execRespIndexPeakStackWithVec
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64)
    (bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  let init' : Avx2AbiInitState :=
    { base := { init with readable := [(init.rdi, init.rdx)] },
      ymmInit := ymmInit,
      zmmHiInit := zmmHiInit,
      kInit := kInit }
  match X86_64RespIndexSem.decodeRespIndexProgram bytes with
  | none => none
  | some prog =>
      execRespIndexLoopPeakStack fuel prog 0 init.retAddr init.rsp0
        (initAvx2StateFromAbi [(init.rsi, init.rcx <<< 3#64)] init') 0

def execRespIndexPeakStack (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  execRespIndexPeakStackWithVec (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64) bytes writable fuel init

/-- Universal resource-bounded soundness of `resp_index_lf_avx512` from **ANY** incoming vector and
opmask register state `(ymmInit, zmmHiInit, kInit)`, with execution-derived peak stack observer
`execRespIndexPeakStackWithVec`. -/
theorem resp_index_lf_avx512_resource_sound_any_vec (fnHash : String := respIndexLfAvx512DefaultHash)
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :
    CalleeResourceSound (execRespIndexCalleeWithVec ymmInit zmmHiInit kInit)
      (execRespIndexPeakStackWithVec ymmInit zmmHiInit kInit)
      X86_64RespIndexSem.respIndexLfAvx512Bytes (respIndexLfAvx512Contract fnHash) := by
  intro init writable _halign hpre
  rcases hpre with ⟨hn, hmax, ⟨hwrapIn, _⟩, hwrapOut, hdisj, _⟩
  let init' : MemAbiInitState := { init with readable := [(init.rdi, init.rdx)] }
  have hrPre : X86_64RespIndexSem.respIndexPrecond init' init.rdx init.rcx :=
    ⟨rfl, rfl, hn, hmax, rfl, hwrapIn, hwrapOut, hdisj⟩
  let zmmInit : YmmReg → Zmm := fun r => zmmHiInit r ++ ymmInit r
  rcases X86_64RespIndexSem.resp_index_avx512_exec_correct { delim := 0x0A#8 } init'
      zmmInit kInit init.rdx init.rcx hrPre with
    ⟨post, hex, hrax, hmem, _, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  have hymm_eq : (fun r => BitVec.extractLsb' 0 256 (zmmInit r)) = ymmInit :=
    funext (fun r => extractLsb'_0_256_append (zmmHiInit r) (ymmInit r))
  have hzmm_eq : (fun r => BitVec.extractLsb' 256 256 (zmmInit r)) = zmmHiInit :=
    funext (fun r => extractLsb'_256_256_append (zmmHiInit r) (ymmInit r))
  have hex' : X86_64RespIndexSem.execRespIndexAbi X86_64RespIndexSem.respIndexLfAvx512Bytes
      [(init.rsi, init.rcx <<< 3#64)] (X86_64RespIndexSem.respIndexLinearFuel init.rdx.toNat)
      { base := init', ymmInit := ymmInit, zmmHiInit := zmmHiInit, kInit := kInit } = some post := by
    rw [hymm_eq, hzmm_eq] at hex
    simpa [X86_64RespIndexSem.respIndexLfAvx512Bytes, X86_64RespIndexSem.respIndexLfParams] using hex
  have hexCallee : execRespIndexCalleeWithVec ymmInit zmmHiInit kInit
      X86_64RespIndexSem.respIndexLfAvx512Bytes writable
      (X86_64RespIndexSem.respIndexLinearFuel init.rdx.toNat) init = some (liftAvx2PostToMemPost post) := by
    unfold execRespIndexCalleeWithVec
    dsimp only
    rw [hex']; rfl
  have hpeak : execRespIndexPeakStackWithVec ymmInit zmmHiInit kInit
      X86_64RespIndexSem.respIndexLfAvx512Bytes writable
      (X86_64RespIndexSem.respIndexLinearFuel init.rdx.toNat) init = some 0 := by
    unfold execRespIndexPeakStackWithVec X86_64RespIndexSem.respIndexLfAvx512Bytes
    have hdec := X86_64RespIndexSem.decodeRespIndexProgram_buildRespIndexBytes X86_64RespIndexSem.respIndexLfParams
    have hexLoop : X86_64RespIndexSem.execRespIndexLoop (X86_64RespIndexSem.respIndexLinearFuel init.rdx.toNat)
        (X86_64RespIndexSem.respIndexProgDecoded X86_64RespIndexSem.respIndexLfParams) 0 init.retAddr
        (initAvx2StateFromAbi [(init.rsi, init.rcx <<< 3#64)]
          { base := init', ymmInit := ymmInit, zmmHiInit := zmmHiInit, kInit := kInit }) = some post := by
      simpa [X86_64RespIndexSem.execRespIndexAbi, X86_64RespIndexSem.respIndexLfAvx512Bytes, hdec, init'] using hex'
    dsimp only
    rw [hdec]
    exact execRespIndexLoopPeakStack_of_noRsp _ _ _ _ _ _ post respIndex_prog_no_rsp rfl hexLoop
  refine ⟨X86_64RespIndexSem.respIndexLinearFuel init.rdx.toNat, 0, liftAvx2PostToMemPost post,
    Nat.le_refl _, Nat.le_refl _, hexCallee, hpeak,
    ?_, ?_, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
  · simpa [liftAvx2PostToMemPost, respIndexLfAvx512Contract, init'] using hrax
  · intro addr; simp [liftAvx2PostToMemPost, respIndexLfAvx512Contract, hmem, init']

/-- Universal `CalleeSound` of `resp_index_lf_avx512` from **ANY** incoming vector and opmask state
`(ymmInit, zmmHiInit, kInit)`. -/
theorem resp_index_lf_avx512_callee_sound_any_vec (fnHash : String := respIndexLfAvx512DefaultHash)
    (ymmInit : YmmReg → Ymm) (zmmHiInit : YmmReg → BitVec 256) (kInit : KReg → BitVec 64) :
    CalleeSound (execRespIndexCalleeWithVec ymmInit zmmHiInit kInit)
      X86_64RespIndexSem.respIndexLfAvx512Bytes (respIndexLfAvx512Contract fnHash) := by
  intro init writable halign hpre
  rcases resp_index_lf_avx512_resource_sound_any_vec fnHash ymmInit zmmHiInit kInit init writable halign hpre with
    ⟨fuel, _, post, _, _, hex, _, rest⟩
  exact ⟨fuel, post, hex, rest⟩

theorem resp_index_lf_avx512_resource_sound (fnHash : String := respIndexLfAvx512DefaultHash) :
    CalleeResourceSound execRespIndexCallee execRespIndexPeakStack
      X86_64RespIndexSem.respIndexLfAvx512Bytes (respIndexLfAvx512Contract fnHash) :=
  resp_index_lf_avx512_resource_sound_any_vec fnHash (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)

theorem resp_index_lf_avx512_callee_sound (fnHash : String := respIndexLfAvx512DefaultHash) :
    CalleeSound execRespIndexCallee X86_64RespIndexSem.respIndexLfAvx512Bytes (respIndexLfAvx512Contract fnHash) :=
  resp_index_lf_avx512_callee_sound_any_vec fnHash (fun _ => 0#256) (fun _ => 0#256) (fun _ => 0#64)

/-! ============================================================================
    SECTION 2: `ScalarCallIR` AST, Pure Functional Semantics & Static Stack Bound
    ============================================================================ -/

inductive ScalarBinOp where
  | add | sub | mul | band | bor | bxor | shl | shr
  | eq  | ne  | ult | ule  | slt | sle
  deriving DecidableEq, Repr

inductive LoadWidth where
  | u8 | u16 | u32 | u64
  deriving DecidableEq, Repr

@[simp] def LoadWidth.byteWidth : LoadWidth → Nat
  | .u8  => 1
  | .u16 => 2
  | .u32 => 4
  | .u64 => 8

inductive ScalarCallStmt where
  | nop
  | setConst (dst : Nat) (imm : BitVec 64)
  | copy     (dst src : Nat)
  | binOp    (op : ScalarBinOp) (dst lhs rhs : Nat)
  | load     (w : LoadWidth) (dst base idx : Nat)
  | call     (dst : Nat) (calleeIdx : Nat) (calleeHash : String) (args : List Nat)
  | ifNz     (cond : Nat) (thenBody elseBody : ScalarCallStmt)
  | forLoop  (countSlot iterSlot : Nat) (body : ScalarCallStmt)
  | pair     (s1 s2 : ScalarCallStmt)
  deriving DecidableEq, Repr

/-- Build a balanced binary `pair` tree from a statement list (`O(log N)` AST depth!). -/
def seqStmtsFuel : Nat → List ScalarCallStmt → ScalarCallStmt
  | _, [] => .nop
  | _, [s] => s
  | 0, s :: ss => ss.foldl ScalarCallStmt.pair s
  | fuel + 1, ss =>
    let mid := ss.length / 2
    .pair (seqStmtsFuel fuel (ss.take mid)) (seqStmtsFuel fuel (ss.drop mid))

def seqStmts (ss : List ScalarCallStmt) : ScalarCallStmt :=
  seqStmtsFuel 16 ss

structure ScalarCallProg where
  numSlots   : Nat
  frameBytes : Nat
  body       : ScalarCallStmt
  retSlot    : Nat
  deriving DecidableEq, Repr

/-- Exact 64-bit scalar binary operation semantics matching x86_64 hardware (including `cl & 63` shifts). -/
@[simp] def evalScalarBinOp (op : ScalarBinOp) (a b : BitVec 64) : BitVec 64 :=
  match op with
  | .add  => a + b
  | .sub  => a - b
  | .mul  => a * b
  | .band => a &&& b
  | .bor  => a ||| b
  | .bxor => a ^^^ b
  | .shl  => a <<< (b.toNat % 64)
  | .shr  => a >>> (b.toNat % 64)
  | .eq   => if a == b then 1#64 else 0#64
  | .ne   => if a != b then 1#64 else 0#64
  | .ult  => if BitVec.ult a b then 1#64 else 0#64
  | .ule  => if BitVec.ule a b then 1#64 else 0#64
  | .slt  => if BitVec.slt a b then 1#64 else 0#64
  | .sle  => if BitVec.sle a b then 1#64 else 0#64

@[simp] def readLoadWidth (mem : Mem) (addr : BitVec 64) : LoadWidth → BitVec 64
  | .u8  => BitVec.zeroExtend 64 (readU8Bv mem addr)
  | .u16 => BitVec.zeroExtend 64 (readU16 mem addr)
  | .u32 => BitVec.zeroExtend 64 (readU32 mem addr)
  | .u64 => readU64 mem addr

abbrev SlotEnv := Nat → BitVec 64

@[simp] def updateSlot (env : SlotEnv) (s : Nat) (v : BitVec 64) : SlotEnv :=
  fun k => if k == s then v else env k

@[simp] def initSlotEnv (a0 a1 a2 a3 : BitVec 64) : SlotEnv :=
  fun k =>
    match k with
    | 0 => a0
    | 1 => a1
    | 2 => a2
    | 3 => a3
    | _ => 0#64

@[simp] def evalArgAt (env : SlotEnv) (args : List Nat) (i : Nat) : BitVec 64 :=
  match args[i]? with
  | some s => env s
  | none   => 0#64

/-- Pure executable iteration helper for `forLoop`. -/
def evalForIter (step : BitVec 64 → SlotEnv → Mem → SlotEnv × Mem)
    (base : Nat) : Nat → SlotEnv → Mem → SlotEnv × Mem
  | 0, env, mem => (env, mem)
  | k + 1, env, mem =>
    let (env1, mem1) := step (BitVec.ofNat 64 base) env mem
    evalForIter step (base + 1) k env1 mem1

/-- Pure executable compositional semantics of `ScalarCallStmt` against `linkTable`. -/
def evalScalarCallStmt (linkTable : List LinkEntry) :
    ScalarCallStmt → SlotEnv → Mem → SlotEnv × Mem
  | .nop, env, mem => (env, mem)
  | .setConst dst imm, env, mem => (updateSlot env dst imm, mem)
  | .copy dst src, env, mem => (updateSlot env dst (env src), mem)
  | .binOp op dst lhs rhs, env, mem =>
    (updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs)), mem)
  | .load w dst base idx, env, mem =>
    (updateSlot env dst (readLoadWidth mem (env base + env idx) w), mem)
  | .call dst calleeIdx _ args, env, mem =>
    match linkTable[calleeIdx]? with
    | some e =>
      let a0 := evalArgAt env args 0
      let a1 := evalArgAt env args 1
      let a2 := evalArgAt env args 2
      let a3 := evalArgAt env args 3
      (updateSlot env dst (e.contract.specRet a0 a1 a2 a3 mem),
       e.contract.specMem a0 a1 a2 a3 mem)
    | none => (env, mem)
  | .ifNz cond thenBody elseBody, env, mem =>
    if env cond != 0#64 then
      evalScalarCallStmt linkTable thenBody env mem
    else
      evalScalarCallStmt linkTable elseBody env mem
  | .forLoop countSlot iterSlot body, env, mem =>
    let cnt := (env countSlot).toNat
    let env0 := updateSlot env iterSlot 0#64
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (m : Mem) =>
      let (e1, m1) := evalScalarCallStmt linkTable body e m
      (updateSlot e1 iterSlot (i + 1#64), m1)
    evalForIter stepFn 0 cnt env0 mem
  | .pair s1 s2, env, mem =>
    let (env1, mem1) := evalScalarCallStmt linkTable s1 env mem
    evalScalarCallStmt linkTable s2 env1 mem1

/-- Pure executable semantics of a `ScalarCallProg` returning `(retVal, finalMem)`. -/
def evalScalarCallProg (prog : ScalarCallProg) (linkTable : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) : BitVec 64 × Mem :=
  let (env1, mem1) := evalScalarCallStmt linkTable prog.body (initSlotEnv a0 a1 a2 a3) mem
  (env1 prog.retSlot, mem1)

/-- Syntactic check that slot `s` is never written by `stmt`. -/
def slotNotWritten (s : Nat) : ScalarCallStmt → Bool
  | .nop => true
  | .setConst dst _ => dst != s
  | .copy dst _ => dst != s
  | .binOp _ dst _ _ => dst != s
  | .load _ dst _ _ => dst != s
  | .call dst _ _ _ => dst != s
  | .ifNz _ t e => slotNotWritten s t && slotNotWritten s e
  | .forLoop _ iterSlot body => (iterSlot != s) && slotNotWritten s body
  | .pair s1 s2 => slotNotWritten s s1 && slotNotWritten s s2

private theorem evalForIter_preserves {step : BitVec 64 → SlotEnv → Mem → SlotEnv × Mem}
    {s : Nat}
    (hstep : ∀ i env mem, (step i env mem).1 s = env s) :
    ∀ (base k : Nat) (env : SlotEnv) (mem : Mem),
      (evalForIter step base k env mem).1 s = env s := by
  intro base k
  induction k generalizing base with
  | zero => intro env mem; rfl
  | succ k ih =>
    intro env mem
    simp only [evalForIter]
    rw [ih (base + 1) _ _, hstep]

theorem evalScalarCallStmt_preserves_unwritten (linkTable : List LinkEntry)
    (stmt : ScalarCallStmt) (s : Nat) (h : slotNotWritten s stmt = true)
    (env : SlotEnv) (mem : Mem) :
    (evalScalarCallStmt linkTable stmt env mem).1 s = env s := by
  induction stmt generalizing env mem with
  | nop => rfl
  | setConst dst imm =>
    simp only [slotNotWritten, bne_iff_ne] at h
    simp [evalScalarCallStmt, updateSlot, Ne.symm h]
  | copy dst src =>
    simp only [slotNotWritten, bne_iff_ne] at h
    simp [evalScalarCallStmt, updateSlot, Ne.symm h]
  | binOp op dst lhs rhs =>
    simp only [slotNotWritten, bne_iff_ne] at h
    simp [evalScalarCallStmt, updateSlot, Ne.symm h]
  | load w dst base idx =>
    simp only [slotNotWritten, bne_iff_ne] at h
    simp [evalScalarCallStmt, updateSlot, Ne.symm h]
  | call dst cIdx cHash args =>
    simp only [slotNotWritten, bne_iff_ne] at h
    simp only [evalScalarCallStmt]
    cases linkTable[cIdx]? with
    | none => rfl
    | some e => simp [updateSlot, Ne.symm h]
  | ifNz cond t e iht ihe =>
    simp only [slotNotWritten, Bool.and_eq_true] at h
    simp only [evalScalarCallStmt]
    split
    · exact iht h.1 env mem
    · exact ihe h.2 env mem
  | forLoop countSlot iterSlot body ihb =>
    simp only [slotNotWritten, Bool.and_eq_true, bne_iff_ne] at h
    simp only [evalScalarCallStmt]
    have hstep : ∀ i e m,
        (let (e1, m1) := evalScalarCallStmt linkTable body e m
         (updateSlot e1 iterSlot (i + 1#64), m1)).1 s = e s := by
      intro i e m
      simp only [updateSlot, beq_iff_eq, Ne.symm h.1, ↓reduceIte]
      exact ihb h.2 e m
    rw [evalForIter_preserves hstep]
    simp [updateSlot, Ne.symm h.1]
  | pair s1 s2 ih1 ih2 =>
    simp only [slotNotWritten, Bool.and_eq_true] at h
    simp only [evalScalarCallStmt]
    rw [ih2 h.2, ih1 h.1]

/-- Compositional runtime safety predicate for `ScalarCallStmt`:
- Every executed `load` lies within `readable`.
- Every executed `call` satisfies the target `CalleeContract.precond`.
- Every executed `forLoop` has bounded trip count `< 2^62`. -/
def ForIterSafe (stepEval : BitVec 64 → SlotEnv → Mem → SlotEnv × Mem)
    (stepSafe : BitVec 64 → SlotEnv → Mem → Prop)
    (base : Nat) : Nat → SlotEnv → Mem → Prop
  | 0, _, _ => True
  | k + 1, env, mem =>
    stepSafe (BitVec.ofNat 64 base) env mem ∧
    let (env1, mem1) := stepEval (BitVec.ofNat 64 base) env mem
    ForIterSafe stepEval stepSafe (base + 1) k env1 mem1

def StmtSafe (linkTable : List LinkEntry) (readable writable : List MemRange) :
    ScalarCallStmt → SlotEnv → Mem → Prop
  | .nop, _, _ => True
  | .setConst _ _, _, _ => True
  | .copy _ _, _, _ => True
  | .binOp _ _ _ _, _, _ => True
  | .load w _ base idx, env, _ =>
    inAnyRangeSpanB (env base + env idx) w.byteWidth readable = true
  | .call _ calleeIdx _ args, env, mem =>
    ∃ e, linkTable[calleeIdx]? = some e ∧
      e.contract.precond
        (evalArgAt env args 0) (evalArgAt env args 1)
        (evalArgAt env args 2) (evalArgAt env args 3)
        mem readable writable
  | .ifNz cond t e, env, mem =>
    if env cond != 0#64 then
      StmtSafe linkTable readable writable t env mem
    else
      StmtSafe linkTable readable writable e env mem
  | .forLoop countSlot iterSlot body, env, mem =>
    (env countSlot).toNat < 2 ^ 62 ∧
    let env0 := updateSlot env iterSlot 0#64
    let stepEval := fun (i : BitVec 64) (e : SlotEnv) (m : Mem) =>
      let (e1, m1) := evalScalarCallStmt linkTable body e m
      (updateSlot e1 iterSlot (i + 1#64), m1)
    let stepSafe := fun (_ : BitVec 64) (e : SlotEnv) (m : Mem) =>
      StmtSafe linkTable readable writable body e m
    ForIterSafe stepEval stepSafe 0 (env countSlot).toNat env0 mem
  | .pair s1 s2, env, mem =>
    StmtSafe linkTable readable writable s1 env mem ∧
    let (env1, mem1) := evalScalarCallStmt linkTable s1 env mem
    StmtSafe linkTable readable writable s2 env1 mem1

def addUniqueNat (s : Nat) (l : List Nat) : List Nat :=
  if l.contains s then l else s :: l

def listInterNat (a b : List Nat) : List Nat :=
  a.filter (fun x => b.contains x)

theorem mem_addUniqueNat {s x : Nat} {l : List Nat} :
    x ∈ addUniqueNat s l ↔ x = s ∨ x ∈ l := by
  unfold addUniqueNat
  split
  · rename_i hc
    have hs : s ∈ l := List.contains_iff_mem.mp hc
    constructor
    · intro hx; exact Or.inr hx
    · intro h; rcases h with rfl | hx <;> assumption
  · simp [List.mem_cons]

theorem mem_listInterNat {x : Nat} {a b : List Nat} :
    x ∈ listInterNat a b ↔ x ∈ a ∧ x ∈ b := by
  simp [listInterNat, List.mem_filter]

/-- Must-define (definite initialization) dataflow checker over stack slots:
- Starts from `[0, 1, 2, 3]` (written by the prologue's 4 argument stores).
- Every slot read (`src`, `lhs`, `rhs`, `base`, `idx`, `args`, `cond`, `countSlot`) MUST be in `defInit`.
- Every slot write (`dst`) adds `dst` to `defInit`.
- `ifNz` joins branches by set **intersection** (`listInterNat`), rejecting reads of slots initialized on only one branch.
- `forLoop` checks body with `iterSlot` initialized, and keeps post-loop `defInit` equal to pre-loop `defInit` (sound for 0-trip loops!). -/
def checkStmtDefInit (defInit : List Nat) : ScalarCallStmt → Option (List Nat)
  | .nop => some defInit
  | .setConst dst _ => some (addUniqueNat dst defInit)
  | .copy dst src =>
    if defInit.contains src then some (addUniqueNat dst defInit) else none
  | .binOp _ dst lhs rhs =>
    if defInit.contains lhs && defInit.contains rhs then some (addUniqueNat dst defInit) else none
  | .load _ dst base idx =>
    if defInit.contains base && defInit.contains idx then some (addUniqueNat dst defInit) else none
  | .call dst _ _ args =>
    if args.all (fun a => defInit.contains a) then some (addUniqueNat dst defInit) else none
  | .ifNz cond t e =>
    if !defInit.contains cond then none
    else
      match checkStmtDefInit defInit t, checkStmtDefInit defInit e with
      | some dT, some dE => some (listInterNat dT dE)
      | _, _ => none
  | .forLoop countSlot iterSlot body =>
    if !defInit.contains countSlot then none
    else
      match checkStmtDefInit (addUniqueNat iterSlot defInit) body with
      | some _ => some defInit
      | none => none
  | .pair s1 s2 =>
    match checkStmtDefInit defInit s1 with
    | some d1 => checkStmtDefInit d1 s2
    | none => none

/-- Program-level definite-initialization check: body must pass from `[0, 1, 2, 3]` and `prog.retSlot`
must be definitely initialized at function exit! -/
def checkProgDefInit (prog : ScalarCallProg) : Bool :=
  match checkStmtDefInit [0, 1, 2, 3] prog.body with
  | some dEnd => dEnd.contains prog.retSlot
  | none => false

theorem checkStmtDefInit_mono : ∀ (stmt : ScalarCallStmt) (d d' : List Nat),
    checkStmtDefInit d stmt = some d' → ∀ x ∈ d, x ∈ d' := by
  intro stmt
  induction stmt with
  | nop =>
    intro d d' h x hx; simp only [checkStmtDefInit, Option.some.injEq] at h; subst h; exact hx
  | setConst dst _ =>
    intro d d' h x hx; simp only [checkStmtDefInit, Option.some.injEq] at h; subst h
    exact mem_addUniqueNat.mpr (Or.inr hx)
  | copy dst src =>
    intro d d' h x hx; simp only [checkStmtDefInit] at h; split at h
    · injection h with h; subst h; exact mem_addUniqueNat.mpr (Or.inr hx)
    · cases h
  | binOp op dst lhs rhs =>
    intro d d' h x hx; simp only [checkStmtDefInit] at h; split at h
    · injection h with h; subst h; exact mem_addUniqueNat.mpr (Or.inr hx)
    · cases h
  | load w dst base idx =>
    intro d d' h x hx; simp only [checkStmtDefInit] at h; split at h
    · injection h with h; subst h; exact mem_addUniqueNat.mpr (Or.inr hx)
    · cases h
  | call dst _ _ args =>
    intro d d' h x hx; simp only [checkStmtDefInit] at h; split at h
    · injection h with h; subst h; exact mem_addUniqueNat.mpr (Or.inr hx)
    · cases h
  | ifNz cond t e iht ihe =>
    intro d d' h x hx; simp only [checkStmtDefInit] at h; split at h
    · cases h
    · cases ht : checkStmtDefInit d t with
      | none => rw [ht] at h; cases h
      | some dT =>
        cases he : checkStmtDefInit d e with
        | none => rw [ht, he] at h; cases h
        | some dE =>
          rw [ht, he] at h; injection h with h; subst h
          exact mem_listInterNat.mpr ⟨iht d dT ht x hx, ihe d dE he x hx⟩
  | forLoop countSlot iterSlot body _ =>
    intro d d' h x hx; simp only [checkStmtDefInit] at h; split at h
    · cases h
    · cases hb : checkStmtDefInit (addUniqueNat iterSlot d) body with
      | none => rw [hb] at h; cases h
      | some dB => rw [hb] at h; injection h with h; subst h; exact hx
  | pair s1 s2 ih1 ih2 =>
    intro d d' h x hx; simp only [checkStmtDefInit] at h
    cases h1 : checkStmtDefInit d s1 with
    | none => rw [h1] at h; cases h
    | some d1 => rw [h1] at h; exact ih2 d1 d' h x (ih1 d d1 h1 x hx)

def ProgSafe (prog : ScalarCallProg) (linkTable : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) (readable writable : List MemRange) : Prop :=
  checkProgDefInit prog = true ∧
  StmtSafe linkTable readable writable prog.body (initSlotEnv a0 a1 a2 a3) mem

/-- Frame preservation of `evalScalarCallStmt` whenever all linked callees preserve `writable`. -/
private theorem evalForIter_frame_preserved
    {stepEval : BitVec 64 → SlotEnv → Mem → SlotEnv × Mem}
    {stepSafe : BitVec 64 → SlotEnv → Mem → Prop}
    {writable : List MemRange}
    (hstep : ∀ i e m, stepSafe i e m → memFramePreserved m (stepEval i e m).2 writable) :
    ∀ (base k : Nat) (e : SlotEnv) (m : Mem),
      ForIterSafe stepEval stepSafe base k e m →
      memFramePreserved m (evalForIter stepEval base k e m).2 writable := by
  intro base k
  induction k generalizing base with
  | zero => intro _ m _; exact memFramePreserved_refl m writable
  | succ k ih =>
    intro e m ⟨hs, hrest⟩
    simp only [evalForIter]
    exact memFramePreserved_trans (hstep _ e m hs) (ih (base + 1) _ _ hrest)

theorem evalScalarCallStmt_frame_preserved (linkTable : List LinkEntry)
    (hcontracts : ∀ e ∈ linkTable, CalleeFramePreserving e.contract)
    (stmt : ScalarCallStmt) (readable writable : List MemRange)
    (env : SlotEnv) (mem : Mem)
    (hsafe : StmtSafe linkTable readable writable stmt env mem) :
    memFramePreserved mem (evalScalarCallStmt linkTable stmt env mem).2 writable := by
  induction stmt generalizing env mem with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ =>
    exact memFramePreserved_refl mem writable
  | call dst cIdx cHash args =>
    rcases hsafe with ⟨e, hget, hpre⟩
    simp only [evalScalarCallStmt, hget]
    exact hcontracts e (List.mem_of_getElem? hget) _ _ _ _ mem readable writable hpre
  | ifNz cond t e iht ihe =>
    simp only [StmtSafe] at hsafe
    simp only [evalScalarCallStmt]
    split at hsafe
    · rename_i hc; simp [hc]; exact iht env mem hsafe
    · rename_i hc; simp [hc]; exact ihe env mem hsafe
  | forLoop countSlot iterSlot body ihb =>
    rcases hsafe with ⟨_, hiter⟩
    simp only [evalScalarCallStmt]
    exact evalForIter_frame_preserved (fun _ e m hs => by
      dsimp only
      exact ihb e m hs) 0 _ _ _ hiter
  | pair s1 s2 ih1 ih2 =>
    rcases hsafe with ⟨hs1, hs2⟩
    simp only [evalScalarCallStmt]
    exact memFramePreserved_trans (ih1 env mem hs1) (ih2 _ _ hs2)

/-- Maximum extra stack bytes required by any `call` reachable inside `stmt`:
each `call` pushes an 8-byte return address plus `entry.contract.calleeStackBytes`. -/
def maxCalleeCallStack (linkTable : List LinkEntry) : ScalarCallStmt → Nat
  | .nop => 0
  | .setConst _ _ => 0
  | .copy _ _ => 0
  | .binOp _ _ _ _ => 0
  | .load _ _ _ _ => 0
  | .call _ calleeIdx _ _ =>
    match linkTable[calleeIdx]? with
    | some e => 8 + e.contract.calleeStackBytes
    | none   => 0
  | .ifNz _ t e => Nat.max (maxCalleeCallStack linkTable t) (maxCalleeCallStack linkTable e)
  | .forLoop _ _ body => maxCalleeCallStack linkTable body
  | .pair s1 s2 => Nat.max (maxCalleeCallStack linkTable s1) (maxCalleeCallStack linkTable s2)

/-- Exact statically computed stack bound (in bytes) of a non-recursive caller DAG:
`8` (saved `rbx`) + `prog.frameBytes` (local slots, 16-byte aligned) + `maxCalleeCallStack`. -/
def staticStackBound (prog : ScalarCallProg) (linkTable : List LinkEntry) : Nat :=
  8 + prog.frameBytes + maxCalleeCallStack linkTable prog.body

/-- Exact instruction-step budget per binary ALU/compare core sequence (`1` for ALU, `3` for CMP). -/
@[simp] def binOpCoreSteps : ScalarBinOp → Nat
  | .eq | .ne | .ult | .ule | .slt | .sle => 3
  | _ => 1

/-- Exact instruction-step budget for a `forLoop` over `k` remaining iterations. -/
def evalForStepBound (linkTable : List LinkEntry) (iterSlot : Nat) (body : ScalarCallStmt)
    (stepFn : SlotEnv → Mem → Nat) (base : Nat) : Nat → SlotEnv → Mem → Nat
  | 0, _, _ => 4
  | k + 1, env, mem =>
    let sBody := stepFn env mem
    let (e1, m1) := evalScalarCallStmt linkTable body env mem
    let eNext := updateSlot e1 iterSlot (BitVec.ofNat 64 base + 1#64)
    4 + sBody + 4 + evalForStepBound linkTable iterSlot body stepFn (base + 1) k eNext m1

/-- Exact instruction-step budget (bounded-step execution, `AGENTS.md §2.6`) for `ScalarCallStmt`. -/
def evalStmtStepBound (linkTable : List LinkEntry) :
    ScalarCallStmt → SlotEnv → Mem → Nat
  | .nop, _, _ => 0
  | .setConst _ _, _, _ => 2
  | .copy _ _, _, _ => 2
  | .binOp op _ _ _, _, _ => 2 + (binOpCoreSteps op + 1)
  | .load _ _ _ _, _, _ => 4
  | .call _ _ _ args, _, _ => args.length + 2
  | .ifNz cond t e, env, mem =>
    if env cond != 0#64 then
      3 + (evalStmtStepBound linkTable t env mem + 1)
    else
      3 + evalStmtStepBound linkTable e env mem
  | .forLoop countSlot iterSlot body, env, mem =>
    2 + evalForStepBound linkTable iterSlot body (evalStmtStepBound linkTable body)
          0 (env countSlot).toNat (updateSlot env iterSlot 0#64) mem
  | .pair s1 s2, env, mem =>
    let (e1, m1) := evalScalarCallStmt linkTable s1 env mem
    evalStmtStepBound linkTable s1 env mem + evalStmtStepBound linkTable s2 e1 m1

/-- Exact caller-only instruction-step budget (`6` prologue + body + `4` epilogue) for `ScalarCallProg`
(counting each `call rel32` instruction as `1` caller step; excludes callee internal steps). -/
def callerStepBound (prog : ScalarCallProg) (linkTable : List LinkEntry) (init : MemAbiInitState) : Nat :=
  6 + (evalStmtStepBound linkTable prog.body (initSlotEnv init.rdi init.rsi init.rdx init.rcx) init.mem0 + 4)

/-- Backwards-compatible alias for `callerStepBound` (caller-only step budget). -/
abbrev stepBound := callerStepBound

/-- Inclusive instruction-step budget (caller steps + concrete callee fuel/steps) for a `forLoop`. -/
def evalForInclusiveStepBound (linkTable : List LinkEntry) (iterSlot : Nat) (body : ScalarCallStmt)
    (stepFn : SlotEnv → Mem → Nat) (base : Nat) : Nat → SlotEnv → Mem → Nat
  | 0, _, _ => 4
  | k + 1, env, mem =>
    let sBody := stepFn env mem
    let (e1, m1) := evalScalarCallStmt linkTable body env mem
    let eNext := updateSlot e1 iterSlot (BitVec.ofNat 64 base + 1#64)
    4 + sBody + 4 + evalForInclusiveStepBound linkTable iterSlot body stepFn (base + 1) k eNext m1

/-- Inclusive instruction-step budget for `ScalarCallStmt`: includes each invoked callee's
`calleeStepBound` alongside every caller instruction step! -/
def evalStmtInclusiveStepBound (linkTable : List LinkEntry) :
    ScalarCallStmt → SlotEnv → Mem → Nat
  | .nop, _, _ => 0
  | .setConst _ _, _, _ => 2
  | .copy _ _, _, _ => 2
  | .binOp op _ _ _, _, _ => 2 + (binOpCoreSteps op + 1)
  | .load _ _ _ _, _, _ => 4
  | .call _ calleeIdx _ args, env, mem =>
    let calleeCost :=
      match linkTable[calleeIdx]? with
      | some e =>
        e.contract.calleeStepBound
          (evalArgAt env args 0) (evalArgAt env args 1)
          (evalArgAt env args 2) (evalArgAt env args 3) mem
      | none => 0
    args.length + 2 + calleeCost
  | .ifNz cond t e, env, mem =>
    if env cond != 0#64 then
      3 + (evalStmtInclusiveStepBound linkTable t env mem + 1)
    else
      3 + evalStmtInclusiveStepBound linkTable e env mem
  | .forLoop countSlot iterSlot body, env, mem =>
    2 + evalForInclusiveStepBound linkTable iterSlot body (evalStmtInclusiveStepBound linkTable body)
          0 (env countSlot).toNat (updateSlot env iterSlot 0#64) mem
  | .pair s1 s2, env, mem =>
    let (e1, m1) := evalScalarCallStmt linkTable s1 env mem
    evalStmtInclusiveStepBound linkTable s1 env mem + evalStmtInclusiveStepBound linkTable s2 e1 m1

/-- Raw inclusive total step budget (`6` prologue + body incl. callee fuel + `4` epilogue)
parameterized by entry register values and memory. -/
def inclusiveStepBoundRaw (prog : ScalarCallProg) (linkTable : List LinkEntry)
    (a0 a1 a2 a3 : BitVec 64) (mem0 : Mem) : Nat :=
  6 + (evalStmtInclusiveStepBound linkTable prog.body (initSlotEnv a0 a1 a2 a3) mem0 + 4)

private theorem evalForStepBound_le_inclusive (linkTable : List LinkEntry) (iterSlot : Nat)
    (body : ScalarCallStmt) (f1 f2 : SlotEnv → Mem → Nat)
    (hle : ∀ e m, f1 e m ≤ f2 e m) :
    ∀ (base k : Nat) (env : SlotEnv) (mem : Mem),
      evalForStepBound linkTable iterSlot body f1 base k env mem ≤
      evalForInclusiveStepBound linkTable iterSlot body f2 base k env mem
  | _, 0, _, _ => Nat.le_refl 4
  | base, k + 1, env, mem => by
    unfold evalForStepBound evalForInclusiveStepBound
    have h1 := hle env mem
    cases evalScalarCallStmt linkTable body env mem with
    | mk e1 m1 =>
      dsimp only
      have h2 := evalForStepBound_le_inclusive linkTable iterSlot body f1 f2 hle
        (base + 1) k (updateSlot e1 iterSlot (BitVec.ofNat 64 base + 1#64)) m1
      omega

theorem evalStmtStepBound_le_inclusive (linkTable : List LinkEntry) (stmt : ScalarCallStmt) :
    ∀ (env : SlotEnv) (mem : Mem),
      evalStmtStepBound linkTable stmt env mem ≤ evalStmtInclusiveStepBound linkTable stmt env mem := by
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ =>
    intro _ _; exact Nat.le_refl _
  | call _ _ _ _ =>
    intro _ _; simp only [evalStmtStepBound, evalStmtInclusiveStepBound]; omega
  | ifNz cond t e iht ihe =>
    intro env mem
    simp only [evalStmtStepBound, evalStmtInclusiveStepBound]
    split
    · have := iht env mem; omega
    · have := ihe env mem; omega
  | forLoop countSlot iterSlot body ihb =>
    intro env mem
    simp only [evalStmtStepBound, evalStmtInclusiveStepBound]
    have := evalForStepBound_le_inclusive linkTable iterSlot body
      (evalStmtStepBound linkTable body) (evalStmtInclusiveStepBound linkTable body) ihb
      0 (env countSlot).toNat (updateSlot env iterSlot 0#64) mem
    omega
  | pair s1 s2 ih1 ih2 =>
    intro env mem
    simp only [evalStmtStepBound, evalStmtInclusiveStepBound]
    have h1 := ih1 env mem
    have h2 := ih2 (evalScalarCallStmt linkTable s1 env mem).1 (evalScalarCallStmt linkTable s1 env mem).2
    omega

/-- Static caller-only floor used as a non-zero `Nat → Nat` `calleeFuel` summary for lifted callers
(full input-dependent inclusive budget is given by `calleeStepBound := inclusiveStepBoundRaw`). -/
def staticCallerFuelFloor (prog : ScalarCallProg) : Nat → Nat :=
  fun _ => 6 + 4 + prog.numSlots

/-! ============================================================================
    SECTION 3: Real x86_64 Call + Stack-Frame Operational Semantics
    ============================================================================ -/

/-- Exact little-endian byte encoders/decoders (shared with Rust emitter). -/
@[simp] def u32le (n : Nat) : List UInt8 :=
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256) ]

@[simp] def i32le (x : Int) : List UInt8 :=
  u32le (BitVec.ofInt 32 x).toNat

@[simp] def u64le (v : BitVec 64) : List UInt8 :=
  let n := v.toNat
  [ UInt8.ofNat (n % 256),
    UInt8.ofNat ((n / 256) % 256),
    UInt8.ofNat ((n / 65536) % 256),
    UInt8.ofNat ((n / 16777216) % 256),
    UInt8.ofNat ((n / 4294967296) % 256),
    UInt8.ofNat ((n / 1099511627776) % 256),
    UInt8.ofNat ((n / 281474976710656) % 256),
    UInt8.ofNat ((n / 72057594037927936) % 256) ]

@[simp] def leBytesToU32 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  BitVec.ofNat 32
    (b0.toNat + b1.toNat * 256 + b2.toNat * 65536 + b3.toNat * 16777216)

@[simp] def leBytesToU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  BitVec.ofNat 64
    (b0.toNat +
     b1.toNat * 256 +
     b2.toNat * 65536 +
     b3.toNat * 16777216 +
     b4.toNat * 4294967296 +
     b5.toNat * 1099511627776 +
     b6.toNat * 281474976710656 +
     b7.toNat * 72057594037927936)

private theorem uint8_ofNat_toNat_mod (k : Nat) : (UInt8.ofNat k).toNat = k % 256 := by
  simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]

theorem leBytesToU32_u32le (n : Nat) (hn : n < 2 ^ 32) :
    leBytesToU32
      (UInt8.ofNat (n % 256))
      (UInt8.ofNat ((n / 256) % 256))
      (UInt8.ofNat ((n / 65536) % 256))
      (UInt8.ofNat ((n / 16777216) % 256)) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [leBytesToU32, BitVec.toNat_ofNat, uint8_ofNat_toNat_mod]
  omega

theorem leBytesToU32_i32le_toInt (x : Int) (hlo : -(2 ^ 31 : Int) ≤ x) (hhi : x < 2 ^ 31) :
    let v := BitVec.ofInt 32 x
    (leBytesToU32
      (UInt8.ofNat (v.toNat % 256))
      (UInt8.ofNat ((v.toNat / 256) % 256))
      (UInt8.ofNat ((v.toNat / 65536) % 256))
      (UInt8.ofNat ((v.toNat / 16777216) % 256))).toInt = x := by
  intro v
  have hv_lt : v.toNat < 2 ^ 32 := v.isLt
  rw [leBytesToU32_u32le v.toNat hv_lt]
  have hvv : BitVec.ofNat 32 v.toNat = v := BitVec.eq_of_toNat_eq (by simp)
  rw [hvv]
  change (BitVec.ofInt 32 x).toInt = x
  rw [BitVec.toInt_ofInt]
  change x.bmod 4294967296 = x
  rw [Int.bmod]
  have hlo' : -2147483648 ≤ x := hlo
  have hhi' : x < 2147483648 := hhi
  omega

theorem leBytesToU64_u64le (v : BitVec 64) :
    leBytesToU64
      (UInt8.ofNat (v.toNat % 256))
      (UInt8.ofNat ((v.toNat / 256) % 256))
      (UInt8.ofNat ((v.toNat / 65536) % 256))
      (UInt8.ofNat ((v.toNat / 16777216) % 256))
      (UInt8.ofNat ((v.toNat / 4294967296) % 256))
      (UInt8.ofNat ((v.toNat / 1099511627776) % 256))
      (UInt8.ofNat ((v.toNat / 281474976710656) % 256))
      (UInt8.ofNat ((v.toNat / 72057594037927936) % 256)) = v := by
  apply BitVec.eq_of_toNat_eq
  have hv_lt : v.toNat < 2 ^ 64 := v.isLt
  simp only [leBytesToU64, BitVec.toNat_ofNat, uint8_ofNat_toNat_mod]
  omega

/-- Slot register selector for `[rsp + disp32]` loads/stores. -/
inductive SlotReg where
  | rax | rcx | rdx | rsi | rdi
  deriving DecidableEq, Repr

/-- Decoded x86_64 instruction in the compositional call + stack-frame subset. -/
inductive CallLinkInstr where
  | pushRbx
  | popRbx
  | subRspImm32  (imm : Nat)
  | addRspImm32  (imm : Nat)
  | loadSlot     (r : SlotReg) (disp : Nat)
  | storeSlot    (r : SlotReg) (disp : Nat)
  | movabsRax    (imm : BitVec 64)
  | addRaxRcx
  | subRaxRcx
  | imulRaxRcx
  | andRaxRcx
  | orRaxRcx
  | xorRaxRcx
  | shlRaxCl
  | shrRaxCl
  | cmpRaxRcx
  | seteAl
  | setneAl
  | setbAl
  | setbeAl
  | setlAl
  | setleAl
  | movzxRaxAl
  | loadMem      (w : LoadWidth)
  | testRaxRax
  | jeRel32      (disp : BitVec 32)
  | jaeRel32     (disp : BitVec 32)
  | jmpRel32     (disp : BitVec 32)
  | callRel32    (disp : BitVec 32)
  | xorEaxEax
  | incRax
  | ret
  deriving DecidableEq, Repr

private def decodeRexW81 : List UInt8 → Option (CallLinkInstr × Nat)
  | 0xec :: b0 :: b1 :: b2 :: b3 :: _ => some (.subRspImm32 (leBytesToU32 b0 b1 b2 b3).toNat, 7)
  | 0xc4 :: b0 :: b1 :: b2 :: b3 :: _ => some (.addRspImm32 (leBytesToU32 b0 b1 b2 b3).toNat, 7)
  | _ => none

private def decodeRexW8B : List UInt8 → Option (CallLinkInstr × Nat)
  | 0x84 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.loadSlot .rax (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0x8c :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.loadSlot .rcx (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0x94 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.loadSlot .rdx (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0xb4 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.loadSlot .rsi (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0xbc :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.loadSlot .rdi (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0x04 :: 0x0f :: _ => some (.loadMem .u64, 4)
  | _ => none

private def decodeRexW89 : List UInt8 → Option (CallLinkInstr × Nat)
  | 0x84 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.storeSlot .rax (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0x8c :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.storeSlot .rcx (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0x94 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.storeSlot .rdx (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0xb4 :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.storeSlot .rsi (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | 0xbc :: 0x24 :: b0 :: b1 :: b2 :: b3 :: _ => some (.storeSlot .rdi (leBytesToU32 b0 b1 b2 b3).toNat, 8)
  | _ => none

private def decodeRexW0F : List UInt8 → Option (CallLinkInstr × Nat)
  | 0xaf :: 0xc1 :: _ => some (.imulRaxRcx, 4)
  | 0xb6 :: 0xc0 :: _ => some (.movzxRaxAl, 4)
  | 0xb6 :: 0x04 :: 0x0f :: _ => some (.loadMem .u8, 5)
  | 0xb7 :: 0x04 :: 0x0f :: _ => some (.loadMem .u16, 5)
  | _ => none

private def decodeRexWD3 : List UInt8 → Option (CallLinkInstr × Nat)
  | 0xe0 :: _ => some (.shlRaxCl, 3)
  | 0xe8 :: _ => some (.shrRaxCl, 3)
  | _ => none

/-- Structured first-byte dispatch makes `decodeCallLinkBytes_prefix_mono` O(1) and instant. -/
private def decodeRexW : List UInt8 → Option (CallLinkInstr × Nat)
  | 0x81 :: r => decodeRexW81 r
  | 0x8b :: r => decodeRexW8B r
  | 0x89 :: r => decodeRexW89 r
  | 0x0f :: r => decodeRexW0F r
  | 0xd3 :: r => decodeRexWD3 r
  | 0xb8 :: b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
    some (.movabsRax (leBytesToU64 b0 b1 b2 b3 b4 b5 b6 b7), 10)
  | 0x01 :: 0xc8 :: _ => some (.addRaxRcx, 3)
  | 0x29 :: 0xc8 :: _ => some (.subRaxRcx, 3)
  | 0x21 :: 0xc8 :: _ => some (.andRaxRcx, 3)
  | 0x09 :: 0xc8 :: _ => some (.orRaxRcx, 3)
  | 0x31 :: 0xc8 :: _ => some (.xorRaxRcx, 3)
  | 0x39 :: 0xc8 :: _ => some (.cmpRaxRcx, 3)
  | 0x85 :: 0xc0 :: _ => some (.testRaxRax, 3)
  | 0xff :: 0xc0 :: _ => some (.incRax, 3)
  | _ => none

private def decode0F : List UInt8 → Option (CallLinkInstr × Nat)
  | 0x84 :: b0 :: b1 :: b2 :: b3 :: _ => some (.jeRel32 (leBytesToU32 b0 b1 b2 b3), 6)
  | 0x83 :: b0 :: b1 :: b2 :: b3 :: _ => some (.jaeRel32 (leBytesToU32 b0 b1 b2 b3), 6)
  | 0x94 :: 0xc0 :: _ => some (.seteAl, 3)
  | 0x95 :: 0xc0 :: _ => some (.setneAl, 3)
  | 0x92 :: 0xc0 :: _ => some (.setbAl, 3)
  | 0x96 :: 0xc0 :: _ => some (.setbeAl, 3)
  | 0x9c :: 0xc0 :: _ => some (.setlAl, 3)
  | 0x9e :: 0xc0 :: _ => some (.setleAl, 3)
  | _ => none

/-- Exact x86_64 instruction decoder operating directly on raw bytes `code.drop pc`. -/
def decodeCallLinkBytes : List UInt8 → Option (CallLinkInstr × Nat)
  | 0x53 :: _ => some (.pushRbx, 1)
  | 0x5b :: _ => some (.popRbx, 1)
  | 0xc3 :: _ => some (.ret, 1)
  | 0x31 :: 0xc0 :: _ => some (.xorEaxEax, 2)
  | 0x8b :: 0x04 :: 0x0f :: _ => some (.loadMem .u32, 3)
  | 0xe8 :: b0 :: b1 :: b2 :: b3 :: _ =>
    some (.callRel32 (leBytesToU32 b0 b1 b2 b3), 5)
  | 0xe9 :: b0 :: b1 :: b2 :: b3 :: _ =>
    some (.jmpRel32 (leBytesToU32 b0 b1 b2 b3), 5)
  | 0x0f :: rest => decode0F rest
  | 0x48 :: rest => decodeRexW rest
  | _ => none

@[simp] def decodeCallLinkAt (code : List UInt8) (pc : Nat) : Option (CallLinkInstr × Nat) :=
  decodeCallLinkBytes (code.drop pc)

/-- Slice predicate: `code` contains the exact bytes `bs` starting at byte offset `pc`. -/
def hasBytesAt (code : List UInt8) (pc : Nat) (bs : List UInt8) : Prop :=
  code.drop pc = bs ++ code.drop (pc + bs.length)

theorem hasBytesAt_nil (code : List UInt8) (pc : Nat) : hasBytesAt code pc [] := by
  simp [hasBytesAt]

theorem hasBytesAt_append {code : List UInt8} {pc : Nat} {bs1 bs2 : List UInt8} :
    hasBytesAt code pc (bs1 ++ bs2) ↔
    hasBytesAt code pc bs1 ∧ hasBytesAt code (pc + bs1.length) bs2 := by
  unfold hasBytesAt
  constructor
  · intro h
    have h2 : code.drop (pc + bs1.length) = bs2 ++ code.drop (pc + bs1.length + bs2.length) := by
      have hd := congrArg (List.drop bs1.length) h
      rw [List.drop_drop, List.append_assoc, List.drop_left,
          List.length_append, ← Nat.add_assoc] at hd
      exact hd
    refine ⟨?_, h2⟩
    have h1 : code.drop pc = bs1 ++ (bs2 ++ code.drop (pc + bs1.length + bs2.length)) := by
      simpa [List.append_assoc, List.length_append, Nat.add_assoc] using h
    rw [h1, ← h2]
  · rintro ⟨h1, h2⟩
    rw [h1, h2, ← List.append_assoc]
    simp [List.length_append, Nat.add_assoc]

theorem hasBytesAt_append_right {callerBytes rest : List UInt8} {pc : Nat} {bs : List UInt8}
    (h : hasBytesAt callerBytes pc bs) (hle : pc + bs.length ≤ callerBytes.length) :
    hasBytesAt (callerBytes ++ rest) pc bs := by
  unfold hasBytesAt at h ⊢
  rw [List.drop_append_of_le_length (by omega), h, List.append_assoc,
      List.drop_append_of_le_length hle]

/-- Concrete boolean x86_64 status flags for the scalar call-link machine. -/
structure CallFlags where
  zf : Bool
  sf : Bool
  of : Bool
  cf : Bool
  deriving DecidableEq, Repr

/-- Adversarial caller-saved register + flags havoc applied after every `call rel32`
(System V AMD64: `rcx, rdx, rsi, rdi, r8, r9, r10, r11, flags` are volatile across calls!). -/
structure CallerSavedHavoc where
  rcx   : BitVec 64
  rdx   : BitVec 64
  rsi   : BitVec 64
  rdi   : BitVec 64
  r8    : BitVec 64
  r9    : BitVec 64
  r10   : BitVec 64
  r11   : BitVec 64
  flags : CallFlags

/-- Full x86_64 execution state for compositional `call rel32` + stack-frame callers. -/
structure CallLinkState where
  rax          : BitVec 64
  rcx          : BitVec 64
  rdx          : BitVec 64
  rbx          : BitVec 64
  rsp          : BitVec 64
  rbp          : BitVec 64
  rsi          : BitVec 64
  rdi          : BitVec 64
  r8           : BitVec 64
  r9           : BitVec 64
  r10          : BitVec 64
  r11          : BitVec 64
  r12          : BitVec 64
  r13          : BitVec 64
  r14          : BitVec 64
  r15          : BitVec 64
  flags        : CallFlags
  mem          : Mem
  stackMem     : Mem
  rsp0         : BitVec 64
  stackDepth   : Nat
  stackAlloc   : Nat
  stackLimit   : Nat
  maxStackUsed : Nat
  savedRbx     : List (BitVec 64)
  readable     : List MemRange
  writable     : List MemRange
  pc           : Nat
  halted       : Bool
  retPc        : BitVec 64
  callCount    : Nat

@[simp] def initCallLinkState (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) : CallLinkState :=
  { rax := init.rax0, rcx := init.rcx, rdx := init.rdx, rbx := init.rbx0,
    rsp := init.rsp0, rbp := init.rbp0, rsi := init.rsi, rdi := init.rdi,
    r8 := init.r8_0, r9 := init.r9_0, r10 := init.r10_0, r11 := init.r11_0,
    r12 := init.r12_0, r13 := init.r13_0, r14 := init.r14_0, r15 := init.r15_0,
    flags := { zf := init.zf0.getD false, sf := init.sf0.getD false,
               of := init.of0.getD false, cf := init.cf0.getD false },
    mem := init.mem0,
    stackMem := stackMem0,
    rsp0 := init.rsp0,
    stackDepth := 0,
    stackAlloc := 0,
    stackLimit := stackLimit,
    maxStackUsed := 0,
    savedRbx := [],
    readable := init.readable,
    writable := writable,
    pc := 0,
    halted := false,
    retPc := init.retAddr,
    callCount := 0 }

@[simp] def getSlotReg (st : CallLinkState) : SlotReg → BitVec 64
  | .rax => st.rax
  | .rcx => st.rcx
  | .rdx => st.rdx
  | .rsi => st.rsi
  | .rdi => st.rdi

@[simp] def setSlotReg (st : CallLinkState) (r : SlotReg) (v : BitVec 64) : CallLinkState :=
  match r with
  | .rax => { st with rax := v }
  | .rcx => { st with rcx := v }
  | .rdx => { st with rdx := v }
  | .rsi => { st with rsi := v }
  | .rdi => { st with rdi := v }

@[simp] def cmpFlags64 (a b : BitVec 64) : CallFlags :=
  let diff := a - b
  let aNeg := a.msb
  let bNeg := b.msb
  let dNeg := diff.msb
  { zf := diff == 0#64,
    sf := dNeg,
    of := (aNeg != bNeg) && (aNeg != dNeg),
    cf := BitVec.ult a b }

private theorem cmpFlags64_zf (a b : BitVec 64) :
    (cmpFlags64 a b).zf = (a == b) := by
  simp only [cmpFlags64]
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#64 := by
      intro hz; apply h
      have h1 : (a - b) + b = 0#64 + b := congrArg (· + b) hz
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      exact h1
    simp [beq_false_of_ne h, beq_false_of_ne hne]

private theorem bv64_msb_iff_ge (x : BitVec 64) :
    x.msb = true ↔ 2 ^ 63 ≤ x.toNat := by
  rw [BitVec.msb_eq_decide]
  simp

private theorem bv64_toInt_eq (x : BitVec 64) :
    x.toInt = if x.toNat < 2 ^ 63 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 64 := by
  rw [BitVec.toInt]
  split <;> split <;> omega

private theorem cmpFlags64_sf_xor_of (a b : BitVec 64) :
    ((cmpFlags64 a b).sf != (cmpFlags64 a b).of) = BitVec.slt a b := by
  simp only [cmpFlags64, BitVec.slt]
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hsub : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := BitVec.toNat_sub a b
  have ha_iff := bv64_msb_iff_ge a
  have hb_iff := bv64_msb_iff_ge b
  have hd_iff := bv64_msb_iff_ge (a - b)
  rw [bv64_toInt_eq a, bv64_toInt_eq b]
  cases ha : a.msb <;> cases hb : b.msb <;> cases hd : (a - b).msb <;>
    simp only [ha, hb, hd, Bool.bne_false, Bool.bne_true, Bool.false_and, Bool.true_and,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, true_iff, false_iff] at ha_iff hb_iff hd_iff ⊢
  all_goals
    first
    | (symm; rw [decide_eq_true_eq]; split <;> split <;> omega)
    | (symm; rw [decide_eq_false_iff_not]; split <;> split <;> omega)
    | omega

private theorem cmpFlags64_le_signed (a b : BitVec 64) :
    ((cmpFlags64 a b).zf || ((cmpFlags64 a b).sf != (cmpFlags64 a b).of)) = BitVec.sle a b := by
  rw [cmpFlags64_zf, cmpFlags64_sf_xor_of]
  simp only [BitVec.sle, BitVec.slt]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a == b) = false := beq_false_of_ne h
    rw [hne, Bool.false_or]
    have hneq : a.toInt ≠ b.toInt := fun heq => h (BitVec.eq_of_toInt_eq heq)
    by_cases hlt : a.toInt < b.toInt
    · simp [hlt, Int.le_of_lt hlt]
    · have hgt : ¬ a.toInt ≤ b.toInt := by omega
      simp [hlt, hgt]

private theorem cmpFlags64_ule (a b : BitVec 64) :
    ((cmpFlags64 a b).cf || (cmpFlags64 a b).zf) = BitVec.ule a b := by
  rw [cmpFlags64_zf]
  simp only [cmpFlags64, BitVec.ult, BitVec.ule]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a == b) = false := beq_false_of_ne h
    rw [hne, Bool.or_false]
    have hneq : a.toNat ≠ b.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
    by_cases hlt : a.toNat < b.toNat
    · simp [hlt, Nat.le_of_lt hlt]
    · have hgt : ¬ a.toNat ≤ b.toNat := by omega
      simp [hlt, hgt]

/-- Single-step x86_64 transition (compositional abstract-call semantics).
A `call rel32` step is represented as a relation `StepCallLink` because `CalleeContract.precond`
is a general `Prop` (potentially involving universal quantifiers over unbounded spans). -/
inductive StepCallLink (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) : CallLinkState → CallLinkState → Prop where
  | pushRbx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.pushRbx, 1))
      (hlim : st.stackDepth + 8 ≤ st.stackLimit) :
      StepCallLink code linkEnv havoc st
        { st with
          rsp := st.rsp - 8#64,
          stackDepth := st.stackDepth + 8,
          maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8),
          savedRbx := st.rbx :: st.savedRbx,
          pc := st.pc + 1 }
  | popRbx {st : CallLinkState} {v : BitVec 64} {rest : List (BitVec 64)}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.popRbx, 1))
      (hsaved : st.savedRbx = v :: rest)
      (halloc : st.stackAlloc = 0)
      (hdepth : 8 ≤ st.stackDepth) :
      StepCallLink code linkEnv havoc st
        { st with
          rbx := v,
          rsp := st.rsp + 8#64,
          stackDepth := st.stackDepth - 8,
          savedRbx := rest,
          pc := st.pc + 1 }
  | subRspImm32 {st : CallLinkState} {imm : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.subRspImm32 imm, 7))
      (hlim : st.stackDepth + imm ≤ st.stackLimit) :
      StepCallLink code linkEnv havoc st
        { st with
          rsp := st.rsp - BitVec.ofNat 64 imm,
          stackDepth := st.stackDepth + imm,
          stackAlloc := st.stackAlloc + imm,
          maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + imm),
          pc := st.pc + 7 }
  | addRspImm32 {st : CallLinkState} {imm : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.addRspImm32 imm, 7))
      (halloc : imm ≤ st.stackAlloc)
      (hdepth : imm ≤ st.stackDepth) :
      StepCallLink code linkEnv havoc st
        { st with
          rsp := st.rsp + BitVec.ofNat 64 imm,
          stackDepth := st.stackDepth - imm,
          stackAlloc := st.stackAlloc - imm,
          pc := st.pc + 7 }
  | loadSlot {st : CallLinkState} {r : SlotReg} {disp : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.loadSlot r disp, 8))
      (hbound : disp + 8 ≤ st.stackAlloc) :
      StepCallLink code linkEnv havoc st
        { setSlotReg st r (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 disp)) with
          pc := st.pc + 8 }
  | storeSlot {st : CallLinkState} {r : SlotReg} {disp : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.storeSlot r disp, 8))
      (hbound : disp + 8 ≤ st.stackAlloc) :
      StepCallLink code linkEnv havoc st
        { st with
          stackMem := writeU64 st.stackMem (st.rsp + BitVec.ofNat 64 disp) (getSlotReg st r),
          pc := st.pc + 8 }
  | movabsRax {st : CallLinkState} {imm : BitVec 64}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.movabsRax imm, 10)) :
      StepCallLink code linkEnv havoc st { st with rax := imm, pc := st.pc + 10 }
  | addRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.addRaxRcx, 3)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax + st.rcx, pc := st.pc + 3 }
  | subRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.subRaxRcx, 3)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax - st.rcx, pc := st.pc + 3 }
  | imulRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.imulRaxRcx, 4)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax * st.rcx, pc := st.pc + 4 }
  | andRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.andRaxRcx, 3)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax &&& st.rcx, pc := st.pc + 3 }
  | orRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.orRaxRcx, 3)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax ||| st.rcx, pc := st.pc + 3 }
  | xorRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.xorRaxRcx, 3)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax ^^^ st.rcx, pc := st.pc + 3 }
  | shlRaxCl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.shlRaxCl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := st.rax <<< (st.rcx.toNat % 64), pc := st.pc + 3 }
  | shrRaxCl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.shrRaxCl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := st.rax >>> (st.rcx.toNat % 64), pc := st.pc + 3 }
  | cmpRaxRcx {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3)) :
      StepCallLink code linkEnv havoc st
        { st with flags := cmpFlags64 st.rax st.rcx, pc := st.pc + 3 }
  | seteAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.seteAl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := (st.rax &&& 0xffffffffffffff00#64) ||| (if st.flags.zf then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setneAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.setneAl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := (st.rax &&& 0xffffffffffffff00#64) ||| (if !st.flags.zf then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setbAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.setbAl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := (st.rax &&& 0xffffffffffffff00#64) ||| (if st.flags.cf then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setbeAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.setbeAl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := (st.rax &&& 0xffffffffffffff00#64) ||| (if st.flags.cf || st.flags.zf then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setlAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.setlAl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := (st.rax &&& 0xffffffffffffff00#64) ||| (if st.flags.sf != st.flags.of then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | setleAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.setleAl, 3)) :
      StepCallLink code linkEnv havoc st
        { st with rax := (st.rax &&& 0xffffffffffffff00#64) ||| (if st.flags.zf || (st.flags.sf != st.flags.of) then 1#64 else 0#64),
                  pc := st.pc + 3 }
  | movzxRaxAl {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.movzxRaxAl, 4)) :
      StepCallLink code linkEnv havoc st
        { st with rax := st.rax &&& 0xff#64, pc := st.pc + 4 }
  | loadMem {st : CallLinkState} {w : LoadWidth} {ilen : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.loadMem w, ilen))
      (hauth : inAnyRangeSpanB (st.rdi + st.rcx) w.byteWidth st.readable = true) :
      StepCallLink code linkEnv havoc st
        { st with rax := readLoadWidth st.mem (st.rdi + st.rcx) w, pc := st.pc + ilen }
  | testRaxRax {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.testRaxRax, 3)) :
      StepCallLink code linkEnv havoc st
        { st with flags := { zf := st.rax == 0#64, sf := st.rax.msb, of := false, cf := false },
                  pc := st.pc + 3 }
  | jeRel32 {st : CallLinkState} {disp : BitVec 32} {nextPc : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.jeRel32 disp, 6))
      (htarget : if st.flags.zf then (st.pc + 6 : Int) + disp.toInt = (nextPc : Int)
                 else nextPc = st.pc + 6) :
      StepCallLink code linkEnv havoc st { st with pc := nextPc }
  | jaeRel32 {st : CallLinkState} {disp : BitVec 32} {nextPc : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.jaeRel32 disp, 6))
      (htarget : if !st.flags.cf then (st.pc + 6 : Int) + disp.toInt = (nextPc : Int)
                 else nextPc = st.pc + 6) :
      StepCallLink code linkEnv havoc st { st with pc := nextPc }
  | jmpRel32 {st : CallLinkState} {disp : BitVec 32} {nextPc : Nat}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.jmpRel32 disp, 5))
      (htarget : (st.pc + 5 : Int) + disp.toInt = (nextPc : Int)) :
      StepCallLink code linkEnv havoc st { st with pc := nextPc }
  | callRel32 {st : CallLinkState} {disp : BitVec 32} {targetOff : Nat} {c : CalleeContract}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.callRel32 disp, 5))
      (htarget : (st.pc + 5 : Int) + disp.toInt = (targetOff : Int))
      (hlink : linkEnv (BitVec.ofNat 64 targetOff) = some c)
      (halign : st.rsp.toNat % 16 = 0)
      (hlim : st.stackDepth + 8 + c.calleeStackBytes ≤ st.stackLimit)
      (hpre : c.precond st.rdi st.rsi st.rdx st.rcx st.mem st.readable st.writable) :
      StepCallLink code linkEnv havoc st
        { st with
          rax := c.specRet st.rdi st.rsi st.rdx st.rcx st.mem,
          mem := c.specMem st.rdi st.rsi st.rdx st.rcx st.mem,
          rcx := (havoc st.callCount).rcx, rdx := (havoc st.callCount).rdx,
          rsi := (havoc st.callCount).rsi, rdi := (havoc st.callCount).rdi,
          r8 := (havoc st.callCount).r8, r9 := (havoc st.callCount).r9,
          r10 := (havoc st.callCount).r10, r11 := (havoc st.callCount).r11,
          flags := (havoc st.callCount).flags,
          maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + c.calleeStackBytes),
          pc := st.pc + 5,
          callCount := st.callCount + 1 }
  | xorEaxEax {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.xorEaxEax, 2)) :
      StepCallLink code linkEnv havoc st { st with rax := 0#64, pc := st.pc + 2 }
  | incRax {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.incRax, 3)) :
      StepCallLink code linkEnv havoc st { st with rax := st.rax + 1#64, pc := st.pc + 3 }
  | ret {st : CallLinkState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt code st.pc = some (.ret, 1))
      (hdepth : st.stackDepth = 0)
      (halloc : st.stackAlloc = 0)
      (hsaved : st.savedRbx = []) :
      StepCallLink code linkEnv havoc st
        { st with rsp := st.rsp + 8#64, halted := true }

/-- Multi-step execution relation (exact `n`-step trace). -/
inductive ExecCallLink (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) : Nat → CallLinkState → CallLinkState → Prop where
  | zero (st : CallLinkState) : ExecCallLink code linkEnv havoc 0 st st
  | step {n : Nat} {s0 s1 s2 : CallLinkState}
      (h1 : StepCallLink code linkEnv havoc s0 s1)
      (h2 : ExecCallLink code linkEnv havoc n s1 s2) :
      ExecCallLink code linkEnv havoc (n + 1) s0 s2

theorem ExecCallLink.trans {code linkEnv havoc n1 n2 s0 s1 s2}
    (h1 : ExecCallLink code linkEnv havoc n1 s0 s1)
    (h2 : ExecCallLink code linkEnv havoc n2 s1 s2) :
    ExecCallLink code linkEnv havoc (n1 + n2) s0 s2 := by
  induction h1 with
  | zero => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact .step hs (ih h2)

theorem ExecCallLink.single {code linkEnv havoc s0 s1}
    (h : StepCallLink code linkEnv havoc s0 s1) :
    ExecCallLink code linkEnv havoc 1 s0 s1 :=
  .step h (.zero s1)

/-- Exact step cost of a single `StepCallLink` transition: `1` for any non-`call` instruction,
and `1 + c.calleeStepBound st.rdi st.rsi st.rdx st.rcx st.mem` for `call rel32` to contract `c`. -/
def stepCallCost (code : List UInt8) (linkEnv : LinkEnv) (st : CallLinkState) : Nat :=
  match decodeCallLinkAt code st.pc with
  | some (.callRel32 disp, 5) =>
    let tgt : Int := (st.pc + 5 : Int) + disp.toInt
    if tgt < 0 then 1
    else
      match linkEnv (BitVec.ofNat 64 tgt.toNat) with
      | some c => 1 + c.calleeStepBound st.rdi st.rsi st.rdx st.rcx st.mem
      | none => 1
  | _ => 1

/-- Multi-step execution relation tracking BOTH caller instruction count `callerSteps` AND
inclusive total cost `totalSteps` (caller instructions + callee `calleeStepBound` budgets). -/
inductive ExecCallLinkCost (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) : Nat → Nat → CallLinkState → CallLinkState → Prop where
  | zero (st : CallLinkState) : ExecCallLinkCost code linkEnv havoc 0 0 st st
  | step {n total : Nat} {s0 s1 s2 : CallLinkState}
      (h1 : StepCallLink code linkEnv havoc s0 s1)
      (h2 : ExecCallLinkCost code linkEnv havoc n total s1 s2) :
      ExecCallLinkCost code linkEnv havoc (n + 1) (stepCallCost code linkEnv s0 + total) s0 s2

theorem ExecCallLinkCost.trans {code linkEnv havoc n1 t1 n2 t2 s0 s1 s2}
    (h1 : ExecCallLinkCost code linkEnv havoc n1 t1 s0 s1)
    (h2 : ExecCallLinkCost code linkEnv havoc n2 t2 s1 s2) :
    ExecCallLinkCost code linkEnv havoc (n1 + n2) (t1 + t2) s0 s2 := by
  induction h1 with
  | zero => simpa using h2
  | step hs _ ih =>
    rw [Nat.succ_add, Nat.add_assoc]
    exact .step hs (ih h2)

theorem ExecCallLinkCost.toExecCallLink {code linkEnv havoc n total s0 s1}
    (h : ExecCallLinkCost code linkEnv havoc n total s0 s1) :
    ExecCallLink code linkEnv havoc n s0 s1 := by
  induction h with
  | zero st => exact .zero st
  | step hs _ ih => exact .step hs ih

theorem ExecCallLinkCost.single {code linkEnv havoc s0 s1}
    (h : StepCallLink code linkEnv havoc s0 s1) :
    ExecCallLinkCost code linkEnv havoc 1 (stepCallCost code linkEnv s0) s0 s1 := by
  simpa [Nat.add_zero] using ExecCallLinkCost.step h (.zero s1)

/-- Top-level abstract-call refinement statement for a caller binary `callerBytes`
(tracks BOTH caller-only `callerStepBound` and inclusive `inclusiveStepBoundRaw`!). -/
def CallerRefinesAbstract (prog : ScalarCallProg) (linkTable : List LinkEntry)
    (callerBytes : List UInt8) : Prop :=
  ∀ (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : Nat → CallerSavedHavoc),
    init.rsp0.toNat % 16 = 8 →
    staticStackBound prog linkTable ≤ stackLimit →
    ProgSafe prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
    let spec := evalScalarCallProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∃ (steps : Nat) (post : CallLinkState),
      ExecCallLink callerBytes (mkLinkEnv linkTable) havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ stepBound prog linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ staticStackBound prog linkTable

/-- Strengthened abstract-call refinement tracking inclusive total steps (caller + callees). -/
def CallerRefinesAbstractInclusive (prog : ScalarCallProg) (linkTable : List LinkEntry)
    (callerBytes : List UInt8) : Prop :=
  ∀ (init : MemAbiInitState) (writable : List MemRange)
    (stackLimit : Nat) (stackMem0 : Mem) (havoc : Nat → CallerSavedHavoc),
    init.rsp0.toNat % 16 = 8 →
    staticStackBound prog linkTable ≤ stackLimit →
    ProgSafe prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
    let spec := evalScalarCallProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecCallLinkCost callerBytes (mkLinkEnv linkTable) havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ callerStepBound prog linkTable init ∧
      totalSteps ≤ inclusiveStepBoundRaw prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ staticStackBound prog linkTable

/-! ============================================================================
    SECTION 4: Concrete Linked Binary Semantics & `compositional_call_link_sound`
    ============================================================================ -/

/-- A concrete separately-certified callee linked into a contiguous `.text` image.
Carries its concrete machine executor `execFn` AND its execution-derived `peakStackFn`
directly on the record so callers cannot invent a vacuous `peakFn := fun _ _ _ _ => some 0`! -/
structure LinkedCallee where
  targetOff   : Nat
  contract    : CalleeContract
  calleeBytes : List UInt8
  execFn      : List UInt8 → List MemRange → Nat → MemAbiInitState → Option MemAbiPostState
  peakStackFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option Nat
  sound       : CalleeSound execFn calleeBytes contract

def LinkedCallee.toLinkEntry (lc : LinkedCallee) : LinkEntry :=
  { targetOff := lc.targetOff, contract := lc.contract }

/-- Inclusive total step budget (caller instructions + invoked callee fuel/step budgets)
for a linked `ScalarCallProg` and its `callees`. -/
def inclusiveStepBound (prog : ScalarCallProg) (callees : List LinkedCallee)
    (init : MemAbiInitState) : Nat :=
  inclusiveStepBoundRaw prog (callees.map LinkedCallee.toLinkEntry)
    init.rdi init.rsi init.rdx init.rcx init.mem0

/-- The caller-only step budget is always `≤` the inclusive step budget. -/
theorem callerStepBound_le_inclusiveStepBound (prog : ScalarCallProg) (callees : List LinkedCallee)
    (init : MemAbiInitState) :
    callerStepBound prog (callees.map LinkedCallee.toLinkEntry) init ≤
    inclusiveStepBound prog callees init := by
  unfold callerStepBound inclusiveStepBound inclusiveStepBoundRaw
  have h := evalStmtStepBound_le_inclusive (callees.map LinkedCallee.toLinkEntry) prog.body
    (initSlotEnv init.rdi init.rsi init.rdx init.rcx) init.mem0
  omega

/-- Every linked callee's exact machine bytes sit at `lc.targetOff` inside `linkedImage`,
and `callerBytes` is a `< 2 GiB` prefix of `linkedImage`. -/
def LinkedImageLayout (callerBytes linkedImage : List UInt8) (callees : List LinkedCallee) : Prop :=
  callerBytes.length < 2 ^ 31 ∧
  (∃ tail, linkedImage = callerBytes ++ tail) ∧
  (∀ lc ∈ callees, hasBytesAt linkedImage lc.targetOff lc.calleeBytes)

/-- Concrete linked-binary step relation parameterized by an explicit adversarial
`havoc : Nat → CallerSavedHavoc` schedule (fixing angelic existential havoc!):
non-`call` instructions fetch and execute directly from `linkedImage`, while `call rel32`
looks up the concrete `LinkedCallee` at `targetOff`, verifies its exact bytes sit at
`linkedImage[targetOff..]`, invokes its REAL concrete machine executor `lc.execFn lc.calleeBytes`,
applies `havoc st.callCount` to all caller-saved registers + flags, and resumes at `pc + 5`! -/
inductive StepLinkedBinary (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) :
    CallLinkState → CallLinkState → Prop where
  | callerInstr {st st' : CallLinkState}
      (hnotCall : ∀ disp, decodeCallLinkAt linkedImage st.pc ≠ some (.callRel32 disp, 5))
      (hstep : StepCallLink linkedImage (fun _ => none) havoc st st') :
      StepLinkedBinary linkedImage callees havoc st st'
  | concreteCall {st : CallLinkState} {disp : BitVec 32} {targetOff : Nat}
      {lc : LinkedCallee} {fuel : Nat} {cPost : MemAbiPostState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt linkedImage st.pc = some (.callRel32 disp, 5))
      (htarget : (st.pc + 5 : Int) + disp.toInt = (targetOff : Int))
      (hmem_lc : lc ∈ callees)
      (hoff_eq : lc.targetOff = targetOff)
      (hbytes : hasBytesAt linkedImage targetOff lc.calleeBytes)
      (halign : st.rsp.toNat % 16 = 0)
      (hlim : st.stackDepth + 8 + lc.contract.calleeStackBytes ≤ st.stackLimit)
      (hpre : lc.contract.precond st.rdi st.rsi st.rdx st.rcx st.mem st.readable st.writable)
      (hcalleeExec :
        let cInit : MemAbiInitState :=
          { rdi := st.rdi, rsi := st.rsi, rdx := st.rdx, rcx := st.rcx,
            rax0 := st.rax, r8_0 := st.r8, r9_0 := st.r9, r10_0 := st.r10, r11_0 := st.r11,
            rbx0 := st.rbx, rbp0 := st.rbp, r12_0 := st.r12, r13_0 := st.r13,
            r14_0 := st.r14, r15_0 := st.r15, rsp0 := st.rsp - 8#64,
            zf0 := some st.flags.zf, sf0 := some st.flags.sf,
            of0 := some st.flags.of, cf0 := some st.flags.cf,
            mem0 := st.mem, readable := st.readable, retAddr := BitVec.ofNat 64 (st.pc + 5) }
        lc.execFn lc.calleeBytes st.writable fuel cInit = some cPost ∧
        cPost.rsp = st.rsp ∧
        cPost.retPc = BitVec.ofNat 64 (st.pc + 5)) :
      StepLinkedBinary linkedImage callees havoc st
        (let hv := havoc st.callCount
         { st with
           rax := cPost.rax,
           mem := cPost.mem,
           rbx := cPost.rbx, rbp := cPost.rbp,
           r12 := cPost.r12, r13 := cPost.r13, r14 := cPost.r14, r15 := cPost.r15,
           rcx := hv.rcx, rdx := hv.rdx, rsi := hv.rsi, rdi := hv.rdi,
           r8 := hv.r8, r9 := hv.r9, r10 := hv.r10, r11 := hv.r11,
           flags := hv.flags,
           maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + lc.contract.calleeStackBytes),
           pc := st.pc + 5,
           callCount := st.callCount + 1 })

inductive ExecLinkedBinary (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) :
    Nat → CallLinkState → CallLinkState → Prop where
  | zero (st : CallLinkState) : ExecLinkedBinary linkedImage callees havoc 0 st st
  | step {n : Nat} {s0 s1 s2 : CallLinkState}
      (h1 : StepLinkedBinary linkedImage callees havoc s0 s1)
      (h2 : ExecLinkedBinary linkedImage callees havoc n s1 s2) :
      ExecLinkedBinary linkedImage callees havoc (n + 1) s0 s2

/-- Resource-accounting concrete linked-binary step relation: explicitly charges `1` for
caller instructions and `1 + fuel` (`fuel ≤ lc.contract.calleeStepBound ...`) for each
concrete callee execution, AND checks concrete callee peak stack usage
(`peakStack ≤ lc.contract.calleeStackBytes`, `st.stackDepth + 8 + peakStack ≤ st.stackLimit`)! -/
inductive StepLinkedBinaryResource (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) :
    Nat → CallLinkState → CallLinkState → Prop where
  | callerInstr {st st' : CallLinkState}
      (hnotCall : ∀ disp, decodeCallLinkAt linkedImage st.pc ≠ some (.callRel32 disp, 5))
      (hstep : StepCallLink linkedImage (fun _ => none) havoc st st') :
      StepLinkedBinaryResource linkedImage callees havoc 1 st st'
  | concreteCall {st : CallLinkState} {disp : BitVec 32} {targetOff : Nat}
      {lc : LinkedCallee} {fuel peakStack : Nat} {cPost : MemAbiPostState}
      (hrun : st.halted = false)
      (hdec : decodeCallLinkAt linkedImage st.pc = some (.callRel32 disp, 5))
      (htarget : (st.pc + 5 : Int) + disp.toInt = (targetOff : Int))
      (hmem_lc : lc ∈ callees)
      (hoff_eq : lc.targetOff = targetOff)
      (hbytes : hasBytesAt linkedImage targetOff lc.calleeBytes)
      (halign : st.rsp.toNat % 16 = 0)
      (hpeak_le : peakStack ≤ lc.contract.calleeStackBytes)
      (hfuel_le : fuel ≤ lc.contract.calleeStepBound st.rdi st.rsi st.rdx st.rcx st.mem)
      (hlim : st.stackDepth + 8 + lc.contract.calleeStackBytes ≤ st.stackLimit)
      (hpre : lc.contract.precond st.rdi st.rsi st.rdx st.rcx st.mem st.readable st.writable)
      (hcalleeExec :
        let cInit : MemAbiInitState :=
          { rdi := st.rdi, rsi := st.rsi, rdx := st.rdx, rcx := st.rcx,
            rax0 := st.rax, r8_0 := st.r8, r9_0 := st.r9, r10_0 := st.r10, r11_0 := st.r11,
            rbx0 := st.rbx, rbp0 := st.rbp, r12_0 := st.r12, r13_0 := st.r13,
            r14_0 := st.r14, r15_0 := st.r15, rsp0 := st.rsp - 8#64,
            zf0 := some st.flags.zf, sf0 := some st.flags.sf,
            of0 := some st.flags.of, cf0 := some st.flags.cf,
            mem0 := st.mem, readable := st.readable, retAddr := BitVec.ofNat 64 (st.pc + 5) }
        lc.execFn lc.calleeBytes st.writable fuel cInit = some cPost ∧
        lc.peakStackFn lc.calleeBytes st.writable fuel cInit = some peakStack ∧
        cPost.rsp = st.rsp ∧
        cPost.retPc = BitVec.ofNat 64 (st.pc + 5)) :
      StepLinkedBinaryResource linkedImage callees havoc (1 + fuel) st
        (let hv := havoc st.callCount
         { st with
           rax := cPost.rax,
           mem := cPost.mem,
           rbx := cPost.rbx, rbp := cPost.rbp,
           r12 := cPost.r12, r13 := cPost.r13, r14 := cPost.r14, r15 := cPost.r15,
           rcx := hv.rcx, rdx := hv.rdx, rsi := hv.rsi, rdi := hv.rdi,
           r8 := hv.r8, r9 := hv.r9, r10 := hv.r10, r11 := hv.r11,
           flags := hv.flags,
           maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + lc.contract.calleeStackBytes),
           pc := st.pc + 5,
           callCount := st.callCount + 1 })

/-- Multi-step resource-accounting concrete linked-binary execution tracking BOTH
`callerSteps` AND inclusive `totalSteps` (caller instructions + concrete callee fuel!). -/
inductive ExecLinkedBinaryResource (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) :
    Nat → Nat → CallLinkState → CallLinkState → Prop where
  | zero (st : CallLinkState) : ExecLinkedBinaryResource linkedImage callees havoc 0 0 st st
  | step {n cost total : Nat} {s0 s1 s2 : CallLinkState}
      (h1 : StepLinkedBinaryResource linkedImage callees havoc cost s0 s1)
      (h2 : ExecLinkedBinaryResource linkedImage callees havoc n total s1 s2) :
      ExecLinkedBinaryResource linkedImage callees havoc (n + 1) (cost + total) s0 s2

theorem ExecLinkedBinaryResource.toExecLinkedBinary
    {linkedImage callees havoc n total s0 s1}
    (h : ExecLinkedBinaryResource linkedImage callees havoc n total s0 s1) :
    ExecLinkedBinary linkedImage callees havoc n s0 s1 := by
  induction h with
  | zero st => exact .zero st
  | step hs _ ih =>
    cases hs with
    | callerInstr hnc hst => exact .step (.callerInstr hnc hst) ih
    | concreteCall hrun hdec htarget hmem hoff hbytes halign _ _ hlim hpre hex =>
      exact .step (.concreteCall hrun hdec htarget hmem hoff hbytes halign hlim hpre
        ⟨hex.1, hex.2.2.1, hex.2.2.2⟩) ih

private theorem decode0F_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decode0F bs = some (ins, n)) :
    decode0F (bs ++ tail) = some (ins, n) := by
  unfold decode0F at h ⊢
  split at h <;> try contradiction
  all_goals
    simp only [List.cons_append]
    exact h

private theorem decodeRexW81_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeRexW81 bs = some (ins, n)) : decodeRexW81 (bs ++ tail) = some (ins, n) := by
  unfold decodeRexW81 at h ⊢
  split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeRexW8B_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeRexW8B bs = some (ins, n)) : decodeRexW8B (bs ++ tail) = some (ins, n) := by
  unfold decodeRexW8B at h ⊢
  split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeRexW89_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeRexW89 bs = some (ins, n)) : decodeRexW89 (bs ++ tail) = some (ins, n) := by
  unfold decodeRexW89 at h ⊢
  split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeRexW0F_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeRexW0F bs = some (ins, n)) : decodeRexW0F (bs ++ tail) = some (ins, n) := by
  unfold decodeRexW0F at h ⊢
  split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeRexWD3_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeRexWD3 bs = some (ins, n)) : decodeRexWD3 (bs ++ tail) = some (ins, n) := by
  unfold decodeRexWD3 at h ⊢
  split at h <;> try contradiction
  all_goals simp only [List.cons_append]; exact h

private theorem decodeRexW_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeRexW bs = some (ins, n)) :
    decodeRexW (bs ++ tail) = some (ins, n) := by
  unfold decodeRexW at h ⊢
  split at h <;> try contradiction
  · simp only [List.cons_append]; exact decodeRexW81_prefix_mono h
  · simp only [List.cons_append]; exact decodeRexW8B_prefix_mono h
  · simp only [List.cons_append]; exact decodeRexW89_prefix_mono h
  · simp only [List.cons_append]; exact decodeRexW0F_prefix_mono h
  · simp only [List.cons_append]; exact decodeRexWD3_prefix_mono h
  all_goals simp only [List.cons_append]; exact h

private theorem decodeCallLinkBytes_prefix_mono {bs tail : List UInt8} {ins : CallLinkInstr} {n : Nat}
    (h : decodeCallLinkBytes bs = some (ins, n)) :
    decodeCallLinkBytes (bs ++ tail) = some (ins, n) := by
  unfold decodeCallLinkBytes at h ⊢
  split at h <;> try contradiction
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact h
  · simp only [List.cons_append]; exact decode0F_prefix_mono h
  · simp only [List.cons_append]; exact decodeRexW_prefix_mono h

private theorem decodeCallLinkAt_append_right {callerBytes tail : List UInt8} {pc : Nat}
    {ins : CallLinkInstr} {n : Nat}
    (h : decodeCallLinkAt callerBytes pc = some (ins, n)) :
    decodeCallLinkAt (callerBytes ++ tail) pc = some (ins, n) := by
  unfold decodeCallLinkAt at h ⊢
  by_cases hle : pc ≤ callerBytes.length
  · rw [List.drop_append_of_le_length hle]
    exact decodeCallLinkBytes_prefix_mono h
  · have hnil : callerBytes.drop pc = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil] at h
    simp [decodeCallLinkBytes] at h

private theorem find_linkedCallee_of_mkLinkEnv {callees : List LinkedCallee} {targetOff : Nat}
    {c : CalleeContract}
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (ht_lt : targetOff < 2 ^ 31)
    (hlink : mkLinkEnv (callees.map LinkedCallee.toLinkEntry) (BitVec.ofNat 64 targetOff) = some c) :
    ∃ lc ∈ callees, lc.targetOff = targetOff ∧ lc.contract = c := by
  unfold mkLinkEnv at hlink
  cases hf : (callees.map LinkedCallee.toLinkEntry).find?
      (fun e => BitVec.ofNat 64 e.targetOff == BitVec.ofNat 64 targetOff) with
  | none => rw [hf] at hlink; cases hlink
  | some e =>
    rw [hf] at hlink
    injection hlink with hc
    have hmem_e := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    rcases List.mem_map.mp hmem_e with ⟨lc, hlc_mem, hlc_eq⟩
    subst hlc_eq
    have hlc_lt : lc.targetOff < 2 ^ 31 :=
      (linkTargetsDistinctAux_bound hwf lc.toLinkEntry (List.mem_map_of_mem hlc_mem)).1
    have heq_bv : BitVec.ofNat 64 lc.targetOff = BitVec.ofNat 64 targetOff := eq_of_beq hpred
    have hnat : lc.targetOff = targetOff := by
      have := congrArg BitVec.toNat heq_bv
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    exact ⟨lc, hlc_mem, hnat, hc⟩

/-- Two `CallLinkState`s agree if all fields are identical and `mem` is pointwise equal. -/
private def StateExtEq (s1 s2 : CallLinkState) : Prop :=
  s1.rax = s2.rax ∧ s1.rcx = s2.rcx ∧ s1.rdx = s2.rdx ∧ s1.rbx = s2.rbx ∧
  s1.rsp = s2.rsp ∧ s1.rbp = s2.rbp ∧ s1.rsi = s2.rsi ∧ s1.rdi = s2.rdi ∧
  s1.r8 = s2.r8 ∧ s1.r9 = s2.r9 ∧ s1.r10 = s2.r10 ∧ s1.r11 = s2.r11 ∧
  s1.r12 = s2.r12 ∧ s1.r13 = s2.r13 ∧ s1.r14 = s2.r14 ∧ s1.r15 = s2.r15 ∧
  s1.flags = s2.flags ∧ (∀ a, s1.mem a = s2.mem a) ∧ s1.stackMem = s2.stackMem ∧
  s1.rsp0 = s2.rsp0 ∧ s1.stackDepth = s2.stackDepth ∧ s1.stackAlloc = s2.stackAlloc ∧
  s1.stackLimit = s2.stackLimit ∧ s1.maxStackUsed = s2.maxStackUsed ∧
  s1.savedRbx = s2.savedRbx ∧ s1.readable = s2.readable ∧ s1.writable = s2.writable ∧
  s1.pc = s2.pc ∧ s1.halted = s2.halted ∧ s1.retPc = s2.retPc ∧ s1.callCount = s2.callCount

private theorem mem_funext {m1 m2 : Mem} (h : ∀ a, m1 a = m2 a) : m1 = m2 := funext h

private theorem step_lift_abstract_to_linked
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hstep : StepCallLink callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc s0 s1) :
    StepLinkedBinary linkedImage callees havoc s0 s1 := by
  rcases hlayout with ⟨hlen_lt, ⟨tail, rfl⟩, hcalleeBytes⟩
  cases hstep with
  | callRel32 hrun hdec htarget hlink halign hlim hpre =>
    rename_i disp targetOff c
    have hpc_lt : s0.pc < callerBytes.length := by
      exact Nat.lt_of_not_ge fun hge => by
        have hnil : callerBytes.drop s0.pc = [] := List.drop_eq_nil_of_le hge
        simp [decodeCallLinkAt, hnil, decodeCallLinkBytes] at hdec
    have hdisp_lt : disp.toInt < 2 ^ 31 := BitVec.toInt_lt (x := disp)
    have ht_lt64 : targetOff < 2 ^ 64 := by omega
    have hlc_ex : ∃ lc ∈ callees, lc.targetOff = targetOff ∧ lc.contract = c := by
      unfold mkLinkEnv at hlink
      cases hf : (callees.map LinkedCallee.toLinkEntry).find?
          (fun e => BitVec.ofNat 64 e.targetOff == BitVec.ofNat 64 targetOff) with
      | none => rw [hf] at hlink; cases hlink
      | some e =>
        rw [hf] at hlink
        injection hlink with hc
        have hmem_e := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        rcases List.mem_map.mp hmem_e with ⟨lc, hlc_mem, hlc_eq⟩
        subst hlc_eq
        have hlc_lt : lc.targetOff < 2 ^ 31 :=
          (linkTargetsDistinctAux_bound hwf lc.toLinkEntry (List.mem_map_of_mem hlc_mem)).1
        have heq_bv : BitVec.ofNat 64 lc.targetOff = BitVec.ofNat 64 targetOff := eq_of_beq hpred
        have hnat : lc.targetOff = targetOff := by
          have := congrArg BitVec.toNat heq_bv
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ht_lt64] at this
          exact this
        exact ⟨lc, hlc_mem, hnat, hc⟩
    rcases hlc_ex with ⟨lc, hlc_mem, hlc_off, hlc_c⟩
    subst hlc_c
    let cInit : MemAbiInitState :=
      { rdi := s0.rdi, rsi := s0.rsi, rdx := s0.rdx, rcx := s0.rcx,
        rax0 := s0.rax, r8_0 := s0.r8, r9_0 := s0.r9, r10_0 := s0.r10, r11_0 := s0.r11,
        rbx0 := s0.rbx, rbp0 := s0.rbp, r12_0 := s0.r12, r13_0 := s0.r13,
        r14_0 := s0.r14, r15_0 := s0.r15, rsp0 := s0.rsp - 8#64,
        zf0 := some s0.flags.zf, sf0 := some s0.flags.sf,
        of0 := some s0.flags.of, cf0 := some s0.flags.cf,
        mem0 := s0.mem, readable := s0.readable, retAddr := BitVec.ofNat 64 (s0.pc + 5) }
    have halign_c : cInit.rsp0.toNat % 16 = 8 := by
      have hsub : (s0.rsp - 8#64).toNat = (2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64 := BitVec.toNat_sub s0.rsp 8#64
      have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
      simpa [cInit] using (by omega : ((2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64) % 16 = 8)
    rcases lc.sound cInit s0.writable halign_c hpre with
      ⟨fuel, cPost, hexec, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    have hrsp' : cPost.rsp = s0.rsp := by
      rw [hrsp]; exact BitVec.sub_add_cancel s0.rsp 8#64
    have hmem' : cPost.mem = lc.contract.specMem s0.rdi s0.rsi s0.rdx s0.rcx s0.mem :=
      funext hmem
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    have hbytes_lc : hasBytesAt (callerBytes ++ tail) targetOff lc.calleeBytes := by
      rw [← hlc_off]; exact hcalleeBytes lc hlc_mem
    have hcc := StepLinkedBinary.concreteCall (linkedImage := callerBytes ++ tail) (callees := callees)
      (havoc := havoc) (st := s0) (disp := disp) (targetOff := targetOff) (lc := lc) (fuel := fuel)
      (cPost := cPost)
      hrun hdec' htarget hlc_mem hlc_off hbytes_lc halign hlim hpre
      ⟨hexec, hrsp', hret⟩
    simpa [hrax, hmem', hrbx, hrbp, hr12, hr13, hr14, hr15, cInit] using hcc
  | pushRbx hrun hdec hlim =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.pushRbx hrun hdec' hlim)
  | popRbx hrun hdec hsaved halloc hdepth =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.popRbx hrun hdec' hsaved halloc hdepth)
  | subRspImm32 hrun hdec hlim =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.subRspImm32 hrun hdec' hlim)
  | addRspImm32 hrun hdec halloc hdepth =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.addRspImm32 hrun hdec' halloc hdepth)
  | loadSlot hrun hdec hbound =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.loadSlot hrun hdec' hbound)
  | storeSlot hrun hdec hbound =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.storeSlot hrun hdec' hbound)
  | movabsRax hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.movabsRax hrun hdec')
  | addRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.addRaxRcx hrun hdec')
  | subRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.subRaxRcx hrun hdec')
  | imulRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.imulRaxRcx hrun hdec')
  | andRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.andRaxRcx hrun hdec')
  | orRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.orRaxRcx hrun hdec')
  | xorRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.xorRaxRcx hrun hdec')
  | shlRaxCl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.shlRaxCl hrun hdec')
  | shrRaxCl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.shrRaxCl hrun hdec')
  | cmpRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.cmpRaxRcx hrun hdec')
  | seteAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.seteAl hrun hdec')
  | setneAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.setneAl hrun hdec')
  | setbAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.setbAl hrun hdec')
  | setbeAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.setbeAl hrun hdec')
  | setlAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.setlAl hrun hdec')
  | setleAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.setleAl hrun hdec')
  | movzxRaxAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.movzxRaxAl hrun hdec')
  | loadMem hrun hdec hauth =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.loadMem hrun hdec' hauth)
  | testRaxRax hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.testRaxRax hrun hdec')
  | jeRel32 hrun hdec htarget =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.jeRel32 hrun hdec' htarget)
  | jaeRel32 hrun hdec htarget =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.jaeRel32 hrun hdec' htarget)
  | jmpRel32 hrun hdec htarget =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.jmpRel32 hrun hdec' htarget)
  | xorEaxEax hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.xorEaxEax hrun hdec')
  | incRax hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.incRax hrun hdec')
  | ret hrun hdec hdepth halloc hsaved =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.ret hrun hdec' hdepth halloc hsaved)

private theorem exec_lift_abstract_to_linked
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {n : Nat} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hex : ExecCallLink callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc n s0 s1) :
    ExecLinkedBinary linkedImage callees havoc n s0 s1 := by
  induction hex with
  | zero st => exact .zero st
  | step hs _ ih =>
    exact .step (step_lift_abstract_to_linked hlayout hwf hs) ih

private theorem step_lift_abstract_to_linked_resource
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (hstep : StepCallLink callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc s0 s1) :
    ∃ cost,
      cost ≤ stepCallCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) s0 ∧
      StepLinkedBinaryResource linkedImage callees havoc cost s0 s1 := by
  rcases hlayout with ⟨hlen_lt, ⟨tail, rfl⟩, hcalleeBytes⟩
  cases hstep with
  | callRel32 hrun hdec htarget hlink halign hlim hpre =>
    rename_i disp targetOff c
    have hpc_lt : s0.pc < callerBytes.length := by
      exact Nat.lt_of_not_ge fun hge => by
        have hnil : callerBytes.drop s0.pc = [] := List.drop_eq_nil_of_le hge
        simp [decodeCallLinkAt, hnil, decodeCallLinkBytes] at hdec
    have hdisp_lt : disp.toInt < 2 ^ 31 := BitVec.toInt_lt (x := disp)
    have ht_lt64 : targetOff < 2 ^ 64 := by omega
    have hlc_ex : ∃ lc ∈ callees, lc.targetOff = targetOff ∧ lc.contract = c := by
      unfold mkLinkEnv at hlink
      cases hf : (callees.map LinkedCallee.toLinkEntry).find?
          (fun e => BitVec.ofNat 64 e.targetOff == BitVec.ofNat 64 targetOff) with
      | none => rw [hf] at hlink; cases hlink
      | some e =>
        rw [hf] at hlink
        injection hlink with hc
        have hmem_e := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        rcases List.mem_map.mp hmem_e with ⟨lc, hlc_mem, hlc_eq⟩
        subst hlc_eq
        have hlc_lt : lc.targetOff < 2 ^ 31 :=
          (linkTargetsDistinctAux_bound hwf lc.toLinkEntry (List.mem_map_of_mem hlc_mem)).1
        have heq_bv : BitVec.ofNat 64 lc.targetOff = BitVec.ofNat 64 targetOff := eq_of_beq hpred
        have hnat : lc.targetOff = targetOff := by
          have := congrArg BitVec.toNat heq_bv
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt ht_lt64] at this
          exact this
        exact ⟨lc, hlc_mem, hnat, hc⟩
    rcases hlc_ex with ⟨lc, hlc_mem, hlc_off, hlc_c⟩
    subst hlc_c
    have hlc_res := hres lc hlc_mem
    let cInit : MemAbiInitState :=
      { rdi := s0.rdi, rsi := s0.rsi, rdx := s0.rdx, rcx := s0.rcx,
        rax0 := s0.rax, r8_0 := s0.r8, r9_0 := s0.r9, r10_0 := s0.r10, r11_0 := s0.r11,
        rbx0 := s0.rbx, rbp0 := s0.rbp, r12_0 := s0.r12, r13_0 := s0.r13,
        r14_0 := s0.r14, r15_0 := s0.r15, rsp0 := s0.rsp - 8#64,
        zf0 := some s0.flags.zf, sf0 := some s0.flags.sf,
        of0 := some s0.flags.of, cf0 := some s0.flags.cf,
        mem0 := s0.mem, readable := s0.readable, retAddr := BitVec.ofNat 64 (s0.pc + 5) }
    have halign_c : cInit.rsp0.toNat % 16 = 8 := by
      have hsub : (s0.rsp - 8#64).toNat = (2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64 := BitVec.toNat_sub s0.rsp 8#64
      have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
      simpa [cInit] using (by omega : ((2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64) % 16 = 8)
    rcases hlc_res cInit s0.writable halign_c hpre with
      ⟨fuel, peakStack, cPost, hfuel_le, hpeak_le, hexec, hpeak_eq,
       hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩
    have hrsp' : cPost.rsp = s0.rsp := by
      rw [hrsp]; exact BitVec.sub_add_cancel s0.rsp 8#64
    have hmem' : cPost.mem = lc.contract.specMem s0.rdi s0.rsi s0.rdx s0.rcx s0.mem :=
      funext hmem
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    have hbytes_lc : hasBytesAt (callerBytes ++ tail) targetOff lc.calleeBytes := by
      rw [← hlc_off]; exact hcalleeBytes lc hlc_mem
    have hcost : stepCallCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) s0 =
        1 + lc.contract.calleeStepBound s0.rdi s0.rsi s0.rdx s0.rcx s0.mem := by
      unfold stepCallCost
      rw [hdec]
      have hnonneg : ¬ ((s0.pc + 5 : Int) + disp.toInt < 0) := by omega
      have htoNat : ((s0.pc + 5 : Int) + disp.toInt).toNat = targetOff := by rw [htarget]; rfl
      simp only [hnonneg, ↓reduceIte, htoNat, hlink]
    have hcc := StepLinkedBinaryResource.concreteCall (linkedImage := callerBytes ++ tail)
      (callees := callees) (havoc := havoc) (st := s0) (disp := disp) (targetOff := targetOff)
      (lc := lc) (fuel := fuel) (peakStack := peakStack) (cPost := cPost)
      hrun hdec' htarget hlc_mem hlc_off hbytes_lc halign hpeak_le hfuel_le hlim hpre
      ⟨hexec, hpeak_eq, hrsp', hret⟩
    refine ⟨1 + fuel, by rw [hcost]; exact Nat.add_le_add_left hfuel_le 1, ?_⟩
    simpa [hrax, hmem', hrbx, hrbp, hr12, hr13, hr14, hr15, cInit] using hcc
  | pushRbx hrun hdec hlim =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.pushRbx hrun hdec' hlim)⟩
  | popRbx hrun hdec hsaved halloc hdepth =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.popRbx hrun hdec' hsaved halloc hdepth)⟩
  | subRspImm32 hrun hdec hlim =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.subRspImm32 hrun hdec' hlim)⟩
  | addRspImm32 hrun hdec halloc hdepth =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.addRspImm32 hrun hdec' halloc hdepth)⟩
  | loadSlot hrun hdec hbound =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.loadSlot hrun hdec' hbound)⟩
  | storeSlot hrun hdec hbound =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.storeSlot hrun hdec' hbound)⟩
  | movabsRax hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.movabsRax hrun hdec')⟩
  | addRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.addRaxRcx hrun hdec')⟩
  | subRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.subRaxRcx hrun hdec')⟩
  | imulRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.imulRaxRcx hrun hdec')⟩
  | andRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.andRaxRcx hrun hdec')⟩
  | orRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.orRaxRcx hrun hdec')⟩
  | xorRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.xorRaxRcx hrun hdec')⟩
  | shlRaxCl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.shlRaxCl hrun hdec')⟩
  | shrRaxCl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.shrRaxCl hrun hdec')⟩
  | cmpRaxRcx hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.cmpRaxRcx hrun hdec')⟩
  | seteAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.seteAl hrun hdec')⟩
  | setneAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.setneAl hrun hdec')⟩
  | setbAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.setbAl hrun hdec')⟩
  | setbeAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.setbeAl hrun hdec')⟩
  | setlAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.setlAl hrun hdec')⟩
  | setleAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.setleAl hrun hdec')⟩
  | movzxRaxAl hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.movzxRaxAl hrun hdec')⟩
  | loadMem hrun hdec hauth =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.loadMem hrun hdec' hauth)⟩
  | testRaxRax hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.testRaxRax hrun hdec')⟩
  | jeRel32 hrun hdec htarget =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.jeRel32 hrun hdec' htarget)⟩
  | jaeRel32 hrun hdec htarget =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.jaeRel32 hrun hdec' htarget)⟩
  | jmpRel32 hrun hdec htarget =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.jmpRel32 hrun hdec' htarget)⟩
  | xorEaxEax hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.xorEaxEax hrun hdec')⟩
  | incRax hrun hdec =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.incRax hrun hdec')⟩
  | ret hrun hdec hdepth halloc hsaved =>
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    exact ⟨1, by unfold stepCallCost; rw [hdec]; exact Nat.le_refl 1,
      .callerInstr (fun d heq => by rw [hdec'] at heq; cases heq) (.ret hrun hdec' hdepth halloc hsaved)⟩

private theorem exec_lift_abstract_to_linked_resource
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {n total : Nat} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (hex : ExecCallLinkCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc n total s0 s1) :
    ∃ actualTotal,
      actualTotal ≤ total ∧
      ExecLinkedBinaryResource linkedImage callees havoc n actualTotal s0 s1 := by
  induction hex with
  | zero st => exact ⟨0, Nat.le_refl 0, .zero st⟩
  | step hs _ ih =>
    rcases step_lift_abstract_to_linked_resource hlayout hwf hres hs with ⟨cost, hcost_le, hstepR⟩
    rcases ih with ⟨remTotal, hrem_le, hexR⟩
    exact ⟨cost + remTotal, Nat.add_le_add hcost_le hrem_le, .step hstepR hexR⟩

/-- **Compositional Linking Soundness Theorem (`compositional_call_link_sound`)**:
Universally quantified over ALL adversarial post-call havoc schedules `havoc : Nat → CallerSavedHavoc`
AND arbitrary pre-existing initial stack memory `stackMem0 : Mem`!
If:
1. Caller binary `callerBytes` satisfies abstract-call refinement against `callees.map toLinkEntry`
   (which depends ONLY on each callee's exported `CalleeContract` — NEVER unfolding callee bytes!),
2. `linkedImage = callerBytes ++ tail` embeds every concrete `lc.calleeBytes` at `lc.targetOff`,
3. Each `lc` carries its separately certified `lc.sound : CalleeSound`,
then for EVERY `stackMem0 : Mem` and `havoc : Nat → CallerSavedHavoc`, the **concrete linked binary `linkedImage`**
refines `evalScalarCallProg`, preserves all 6 callee-saved GPRs, restores `rsp = rsp0 + 8`,
preserves caller memory outside `writable`, and obeys the exact `staticStackBound`! -/
theorem compositional_call_link_sound
    (prog : ScalarCallProg)
    (callees : List LinkedCallee)
    (callerBytes linkedImage : List UInt8)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hcaller : CallerRefinesAbstract prog (callees.map LinkedCallee.toLinkEntry) callerBytes)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : staticStackBound prog (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hsafe : ProgSafe prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary linkedImage callees havoc steps (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ stepBound prog linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ staticStackBound prog linkTable := by
  dsimp only
  intro havoc
  let linkTable := callees.map LinkedCallee.toLinkEntry
  rcases hcaller init writable stackLimit stackMem0 havoc halign hstack hsafe with
    ⟨steps, post, hex, hsteps, hhalt, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hlinked := exec_lift_abstract_to_linked hlayout hwf hex
  have hframe_spec : memFramePreserved init.mem0
      (evalScalarCallProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2 writable := by
    unfold evalScalarCallProg
    apply evalScalarCallStmt_frame_preserved linkTable _ prog.body init.readable writable _ init.mem0 hsafe.2
    intro e he
    rcases List.mem_map.mp he with ⟨lc, hlc, rfl⟩
    exact hframes lc hlc
  have hframe_post : memFramePreserved init.mem0 post.mem writable := by
    intro addr hout
    rw [hmem addr]
    exact hframe_spec addr hout
  exact ⟨steps, post, hlinked, hsteps, hhalt, hrax, hmem, hframe_post,
    hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩

/-- **Inclusive Resource-Bounded Compositional Linking Theorem (`compositional_call_link_inclusive_sound`)**:
Strengthens `compositional_call_link_sound` with machine-checked `inclusiveStepBound`
(bounding caller instructions PLUS every actual concrete callee fuel executed!) AND concrete
callee peak stack bounds (`peakStack ≤ lc.contract.calleeStackBytes` via non-vacuous `lc.peakStackFn`),
universally over all `stackMem0 : Mem` and `havoc`! -/
theorem compositional_call_link_inclusive_sound
    (prog : ScalarCallProg)
    (callees : List LinkedCallee)
    (callerBytes linkedImage : List UInt8)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hcaller : CallerRefinesAbstractInclusive prog (callees.map LinkedCallee.toLinkEntry) callerBytes)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : staticStackBound prog (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (hsafe : ProgSafe prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (callerSteps totalSteps : Nat) (post : CallLinkState),
      ExecLinkedBinaryResource linkedImage callees havoc callerSteps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      callerSteps ≤ callerStepBound prog linkTable init ∧
      totalSteps ≤ inclusiveStepBound prog callees init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ staticStackBound prog linkTable := by
  dsimp only
  intro havoc
  let linkTable := callees.map LinkedCallee.toLinkEntry
  rcases hcaller init writable stackLimit stackMem0 havoc halign hstack hsafe with
    ⟨steps, absTotal, post, hex, hsteps, htot, hhalt, hrax, hmem,
     hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  rcases exec_lift_abstract_to_linked_resource hlayout hwf hres hex with ⟨actualTotal, hact_le, hlinkedR⟩
  have hframe_spec : memFramePreserved init.mem0
      (evalScalarCallProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).2 writable := by
    unfold evalScalarCallProg
    apply evalScalarCallStmt_frame_preserved linkTable _ prog.body init.readable writable _ init.mem0 hsafe.2
    intro e he
    rcases List.mem_map.mp he with ⟨lc, hlc, rfl⟩
    exact hframes lc hlc
  have hframe_post : memFramePreserved init.mem0 post.mem writable := by
    intro addr hout
    rw [hmem addr]
    exact hframe_spec addr hout
  exact ⟨steps, actualTotal, post, hlinkedR, hsteps, Nat.le_trans hact_le htot,
    hhalt, hrax, hmem, hframe_post,
    hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩

/-! ============================================================================
    SECTION 5: Single-Pass Linear Generic Validator (`validateScalarCallProg`)
    ============================================================================ -/

/-- Non-structure multi-constructor streaming scan results so Lean's kernel uses
`casesOn` (strict WHNF forcing, ZERO primitive-projection thunk chains!) and `nanoda_bin`
checks 4 KB+ callers in O(N) time and O(log N) stack depth on strict 8 MB stack (`ulimit -s 8192`). -/
inductive PopRes where
  | none
  | some (b : UInt8) (cur : List UInt8) (rest : List (List UInt8))
  deriving DecidableEq, Repr

inductive ScanRes where
  | err
  | ok (cur : List UInt8) (rest : List (List UInt8))
  deriving DecidableEq, Repr

inductive ScanResPc where
  | err
  | ok (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat)
  deriving DecidableEq, Repr

def popFromRest : List (List UInt8) → PopRes
  | [] => .none
  | [] :: rs => popFromRest rs
  | (b :: bs) :: rs => .some b bs rs

def consumeBytes : List UInt8 → List UInt8 → List (List UInt8) → ScanRes
  | [], cur, rest => .ok cur rest
  | e :: es, b :: bs, rest =>
    if b == e then consumeBytes es bs rest else .err
  | e :: es, [], rest =>
    match popFromRest rest with
    | .none => .err
    | .some b bs rs => if b == e then consumeBytes es bs rs else .err

def consumeBytesAt (expected : List UInt8) (cur : List UInt8) (rest : List (List UInt8))
    (pc : Nat) : ScanResPc :=
  match consumeBytes expected cur rest with
  | .err => .err
  | .ok cur' rest' =>
    let pc' := pc + expected.length
    if pc' < 2 ^ 31 then .ok cur' rest' pc' else .err

def isEmptyRest : List (List UInt8) → Bool
  | [] => true
  | [] :: rs => isEmptyRest rs
  | (_ :: _) :: _ => false

def isEmptyChunks : List UInt8 → List (List UInt8) → Bool
  | _ :: _, _ => false
  | [], rest => isEmptyRest rest

private theorem isEmptyRest_sound :
    ∀ (rs : List (List UInt8)), isEmptyRest rs = true → rs.flatten = []
  | [], _ => rfl
  | [] :: rs, h => by simpa [List.flatten] using isEmptyRest_sound rs h
  | (_ :: _) :: _, h => by simp [isEmptyRest] at h

private theorem isEmptyChunks_sound (cur : List UInt8) (rest : List (List UInt8))
    (h : isEmptyChunks cur rest = true) : cur ++ rest.flatten = [] := by
  cases cur with
  | nil => simpa using isEmptyRest_sound rest h
  | cons _ _ => simp [isEmptyChunks] at h

private theorem popFromRest_sound :
    ∀ (rest : List (List UInt8)) (b : UInt8) (bs : List UInt8) (rs : List (List UInt8)),
      popFromRest rest = .some b bs rs →
      rest.flatten = b :: (bs ++ rs.flatten)
  | [], _, _, _, h => by simp [popFromRest] at h
  | (b0 :: bs0) :: cs, b, bs, rs, h => by
    simp only [popFromRest, PopRes.some.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  | [] :: cs, b, bs, rs, h => by
    simp only [popFromRest] at h
    simpa [List.flatten] using popFromRest_sound cs b bs rs h

private theorem consumeBytes_sound (expected : List UInt8) :
    ∀ (cur : List UInt8) (rest : List (List UInt8)) (cur' : List UInt8) (rest' : List (List UInt8)),
      consumeBytes expected cur rest = .ok cur' rest' →
      cur ++ rest.flatten = expected ++ (cur' ++ rest'.flatten) := by
  induction expected with
  | nil =>
    intro cur rest cur' rest' h
    simp only [consumeBytes, ScanRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons e es ih =>
    intro cur rest cur' rest' h
    cases cur with
    | cons b bs =>
      simp only [consumeBytes] at h
      cases hbeq : (b == e) with
      | false => rw [hbeq] at h; simp at h
      | true =>
        rw [hbeq] at h; simp only [↓reduceIte] at h
        have hbe : b = e := eq_of_beq hbeq
        subst hbe
        have htail := ih bs rest cur' rest' h
        simp only [List.cons_append, htail]
    | nil =>
      simp only [consumeBytes] at h
      cases hp : popFromRest rest with
      | none => rw [hp] at h; cases h
      | some b bs rs =>
        rw [hp] at h; dsimp only at h
        cases hbeq : (b == e) with
        | false => rw [hbeq] at h; simp at h
        | true =>
          rw [hbeq] at h; simp only [↓reduceIte] at h
          have hbe : b = e := eq_of_beq hbeq
          subst hbe
          have hpop := popFromRest_sound rest b bs rs hp
          have htail := ih bs rs cur' rest' h
          simp only [List.nil_append, hpop, htail, List.cons_append]

private theorem consumeBytesAt_sound (expected : List UInt8) (cur : List UInt8)
    (rest : List (List UInt8)) (pc : Nat) (cur' : List UInt8) (rest' : List (List UInt8)) (pc' : Nat)
    (h : consumeBytesAt expected cur rest pc = .ok cur' rest' pc') :
    pc' = pc + expected.length ∧ pc' < 2 ^ 31 ∧
    cur ++ rest.flatten = expected ++ (cur' ++ rest'.flatten) := by
  unfold consumeBytesAt at h
  cases hc : consumeBytes expected cur rest with
  | err => rw [hc] at h; cases h
  | ok c1 r1 =>
    rw [hc] at h
    dsimp only at h
    split at h
    · rename_i hlt
      simp only [ScanResPc.ok.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨rfl, hlt, consumeBytes_sound expected cur rest c1 r1 hc⟩
    · cases h

/-- Invariant linking a streaming chunk cursor `(cur, rest, pc)` to the flat machine binary `code`. -/
def CursorMatches (code : List UInt8) (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat) : Prop :=
  code.drop pc = cur ++ rest.flatten ∧ pc ≤ code.length

private theorem cursorMatches_consumeAt {code : List UInt8}
    {cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' : Nat}
    {expected : List UInt8}
    (hm : CursorMatches code cur rest pc)
    (hcon : consumeBytesAt expected cur rest pc = .ok cur' rest' pc') :
    hasBytesAt code pc expected ∧ CursorMatches code cur' rest' pc' ∧
    pc' = pc + expected.length ∧ pc' < 2 ^ 31 := by
  rcases hm with ⟨hdrop, hle⟩
  rcases consumeBytesAt_sound expected cur rest pc cur' rest' pc' hcon with ⟨hpc, hlt, hflat⟩
  have hdrop_eq : code.drop pc = expected ++ (cur' ++ rest'.flatten) := by rw [hdrop, hflat]
  have hdrop' : code.drop pc' = cur' ++ rest'.flatten := by
    have hd := congrArg (List.drop expected.length) hdrop_eq
    rw [List.drop_drop, List.drop_left] at hd
    rw [hpc]; exact hd
  have hle' : pc' ≤ code.length := by
    have hlen := congrArg List.length hdrop_eq
    simp only [List.length_drop, List.length_append] at hlen
    omega
  refine ⟨?_, ⟨hdrop', hle'⟩, hpc, hlt⟩
  unfold hasBytesAt
  rw [hdrop_eq, ← hpc, hdrop']

/-- Exact canonical x86_64 byte emitters (shared byte-for-byte with Rust `nssa_call_emit.rs`). -/
@[simp] def loadSlotBytes (r : SlotReg) (s : Nat) : List UInt8 :=
  let modrm : UInt8 := match r with
    | .rax => 0x84 | .rcx => 0x8c | .rdx => 0x94 | .rsi => 0xb4 | .rdi => 0xbc
  [0x48, 0x8b, modrm, 0x24] ++ u32le (8 * s)

@[simp] def storeSlotBytes (r : SlotReg) (s : Nat) : List UInt8 :=
  let modrm : UInt8 := match r with
    | .rax => 0x84 | .rcx => 0x8c | .rdx => 0x94 | .rsi => 0xb4 | .rdi => 0xbc
  [0x48, 0x89, modrm, 0x24] ++ u32le (8 * s)

@[simp] def prologueBytes (frameBytes : Nat) : List UInt8 :=
  [0x53, 0x48, 0x81, 0xec] ++ u32le frameBytes ++
  storeSlotBytes .rdi 0 ++ storeSlotBytes .rsi 1 ++
  storeSlotBytes .rdx 2 ++ storeSlotBytes .rcx 3

@[simp] def epilogueBytes (retSlot frameBytes : Nat) : List UInt8 :=
  loadSlotBytes .rax retSlot ++ [0x48, 0x81, 0xc4] ++ u32le frameBytes ++ [0x5b, 0xc3]

@[simp] def binOpCoreBytes : ScalarBinOp → List UInt8
  | .add  => [0x48, 0x01, 0xc8]
  | .sub  => [0x48, 0x29, 0xc8]
  | .mul  => [0x48, 0x0f, 0xaf, 0xc1]
  | .band => [0x48, 0x21, 0xc8]
  | .bor  => [0x48, 0x09, 0xc8]
  | .bxor => [0x48, 0x31, 0xc8]
  | .shl  => [0x48, 0xd3, 0xe0]
  | .shr  => [0x48, 0xd3, 0xe8]
  | .eq   => [0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]
  | .ne   => [0x48, 0x39, 0xc8, 0x0f, 0x95, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]
  | .ult  => [0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]
  | .ule  => [0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]
  | .slt  => [0x48, 0x39, 0xc8, 0x0f, 0x9c, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]
  | .sle  => [0x48, 0x39, 0xc8, 0x0f, 0x9e, 0xc0, 0x48, 0x0f, 0xb6, 0xc0]

@[simp] def loadCoreBytes : LoadWidth → List UInt8
  | .u8  => [0x48, 0x0f, 0xb6, 0x04, 0x0f]
  | .u16 => [0x48, 0x0f, 0xb7, 0x04, 0x0f]
  | .u32 => [0x8b, 0x04, 0x0f]
  | .u64 => [0x48, 0x8b, 0x04, 0x0f]

def callArgRegs : List SlotReg := [.rdi, .rsi, .rdx, .rcx]

def marshalArgsBytes : List SlotReg → List Nat → List UInt8
  | _, [] => []
  | [], _ => []
  | r :: rs, s :: ss => loadSlotBytes r s ++ marshalArgsBytes rs ss

/-- Exact static byte length of any `ScalarCallStmt`. -/
def stmtByteLen : ScalarCallStmt → Nat
  | .nop => 0
  | .setConst _ _ => 18
  | .copy _ _ => 16
  | .binOp op _ _ _ => 16 + (binOpCoreBytes op).length + 8
  | .load w _ _ _ => 16 + (loadCoreBytes w).length + 8
  | .call _ _ _ args => 8 * args.length + 13
  | .ifNz _ t e => 22 + stmtByteLen t + stmtByteLen e
  | .forLoop _ _ b => 59 + stmtByteLen b
  | .pair s1 s2 => stmtByteLen s1 + stmtByteLen s2

/-- Single-pass linear statement validator over chunk stream (`O(log N)` stack, zero projection thunks). -/
def validateCallArgs (numSlots : Nat) :
    List SlotReg → List Nat → List UInt8 → List (List UInt8) → Nat → ScanResPc
  | _, [], cur, rest, pc => .ok cur rest pc
  | [], _ :: _, _, _, _ => .err
  | r :: rs, s :: ss, cur, rest, pc =>
    if s < numSlots then
      match consumeBytesAt (loadSlotBytes r s) cur rest pc with
      | .ok cur1 rest1 pc1 => validateCallArgs numSlots rs ss cur1 rest1 pc1
      | .err => .err
    else .err

def validateStmt (numSlots : Nat) (linkTable : List LinkEntry) :
    ScalarCallStmt → List UInt8 → List (List UInt8) → Nat → ScanResPc
  | .nop, cur, rest, pc => .ok cur rest pc
  | .setConst dst imm, cur, rest, pc =>
    if dst < numSlots then
      consumeBytesAt ([0x48, 0xb8] ++ u64le imm ++ storeSlotBytes .rax dst) cur rest pc
    else .err
  | .copy dst src, cur, rest, pc =>
    if dst < numSlots && src < numSlots then
      consumeBytesAt (loadSlotBytes .rax src ++ storeSlotBytes .rax dst) cur rest pc
    else .err
  | .binOp op dst lhs rhs, cur, rest, pc =>
    if dst < numSlots && lhs < numSlots && rhs < numSlots then
      consumeBytesAt (loadSlotBytes .rax lhs ++ loadSlotBytes .rcx rhs ++
        binOpCoreBytes op ++ storeSlotBytes .rax dst) cur rest pc
    else .err
  | .load w dst base idx, cur, rest, pc =>
    if dst < numSlots && base < numSlots && idx < numSlots then
      consumeBytesAt (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++
        loadCoreBytes w ++ storeSlotBytes .rax dst) cur rest pc
    else .err
  | .call dst calleeIdx calleeHash args, cur, rest, pc =>
    if dst < numSlots && args.length ≤ 4 then
      match linkTable[calleeIdx]? with
      | some e =>
        if e.contract.fnHash == calleeHash && e.contract.arity == args.length then
          match validateCallArgs numSlots callArgRegs args cur rest pc with
          | .ok cur1 rest1 pc1 =>
            if pc1 + 5 < 2 ^ 31 then
              let disp : Int := (e.targetOff : Int) - ((pc1 + 5 : Nat) : Int)
              consumeBytesAt ([0xe8] ++ i32le disp ++ storeSlotBytes .rax dst) cur1 rest1 pc1
            else .err
          | .err => .err
        else .err
      | none => .err
    else .err
  | .ifNz cond thenBody elseBody, cur, rest, pc =>
    if cond < numSlots then
      let thenLen := stmtByteLen thenBody
      let elseLen := stmtByteLen elseBody
      if thenLen + 5 < 2 ^ 31 && elseLen < 2 ^ 31 then
        match consumeBytesAt (loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++ i32le (thenLen + 5 : Nat)) cur rest pc with
        | .ok cur1 rest1 pc1 =>
          match validateStmt numSlots linkTable thenBody cur1 rest1 pc1 with
          | .ok cur2 rest2 pc2 =>
            if pc2 == pc1 + thenLen then
              match consumeBytesAt ([0xe9] ++ i32le (elseLen : Nat)) cur2 rest2 pc2 with
              | .ok cur3 rest3 pc3 =>
                match validateStmt numSlots linkTable elseBody cur3 rest3 pc3 with
                | .ok cur4 rest4 pc4 => if pc4 == pc3 + elseLen then .ok cur4 rest4 pc4 else .err
                | .err => .err
              | .err => .err
            else .err
          | .err => .err
        | .err => .err
      else .err
    else .err
  | .forLoop countSlot iterSlot body, cur, rest, pc =>
    if countSlot < numSlots && iterSlot < numSlots &&
       countSlot != iterSlot &&
       slotNotWritten countSlot body && slotNotWritten iterSlot body then
      let bodyLen := stmtByteLen body
      if bodyLen + 49 < 2 ^ 31 then
        let hdr := [0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
                   loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
                   [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (bodyLen + 24 : Nat)
        match consumeBytesAt hdr cur rest pc with
        | .ok cur1 rest1 pc1 =>
          match validateStmt numSlots linkTable body cur1 rest1 pc1 with
          | .ok cur2 rest2 pc2 =>
            if pc2 == pc1 + bodyLen then
              let backDisp : Int := -((bodyLen + 49 : Nat) : Int)
              let latch := loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
                           storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le backDisp
              consumeBytesAt latch cur2 rest2 pc2
            else .err
          | .err => .err
        | .err => .err
      else .err
    else .err
  | .pair s1 s2, cur, rest, pc =>
    match validateStmt numSlots linkTable s1 cur rest pc with
    | .ok cur1 rest1 pc1 => validateStmt numSlots linkTable s2 cur1 rest1 pc1
    | .err => .err

/-- **THE ONE Generic Pure-Kernel Validator (`validateScalarCallProg`)**:
Checks ANY unseen `ScalarCallProg` against its BLAKE3-indexed `linkTable` and raw chunked
x86_64 `.text` bytes (`codeChunks`, where `codeChunks.flatten` is the exact flat binary)
in a SINGLE linear O(N) pass with O(log N) stack depth (strict 8 MB `nanoda_bin` safe)! -/
def validateScalarCallProg (prog : ScalarCallProg) (linkTable : List LinkEntry)
    (codeChunks : List (List UInt8)) : Bool :=
  if 4 ≤ prog.numSlots &&
     prog.retSlot < prog.numSlots &&
     prog.frameBytes % 16 == 0 &&
     8 * prog.numSlots ≤ prog.frameBytes &&
     prog.frameBytes < 2 ^ 31 &&
     linkTableWellFormed linkTable then
    match consumeBytesAt (prologueBytes prog.frameBytes) [] codeChunks 0 with
    | .ok cur1 rest1 pc1 =>
      match validateStmt prog.numSlots linkTable prog.body cur1 rest1 pc1 with
      | .ok cur2 rest2 pc2 =>
        match consumeBytesAt (epilogueBytes prog.retSlot prog.frameBytes) cur2 rest2 pc2 with
        | .ok cur3 rest3 _ => isEmptyChunks cur3 rest3
        | .err => false
      | .err => false
    | .err => false
  else false

/-- Canonical reference x86_64 emitter matching `validateScalarCallProg` byte-for-byte
(useful for Lean self-demos and fuzz vector generation; untrusted in PCC!). -/
def emitStmtBytes (linkTable : List LinkEntry) : ScalarCallStmt → Nat → List UInt8
  | .nop, _ => []
  | .setConst dst imm, _ => [0x48, 0xb8] ++ u64le imm ++ storeSlotBytes .rax dst
  | .copy dst src, _ => loadSlotBytes .rax src ++ storeSlotBytes .rax dst
  | .binOp op dst lhs rhs, _ =>
    loadSlotBytes .rax lhs ++ loadSlotBytes .rcx rhs ++ binOpCoreBytes op ++ storeSlotBytes .rax dst
  | .load w dst base idx, _ =>
    loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++ loadCoreBytes w ++ storeSlotBytes .rax dst
  | .call dst calleeIdx _ args, pc =>
    let argBs := marshalArgsBytes callArgRegs args
    let callPc := pc + argBs.length
    let targetOff := match linkTable[calleeIdx]? with | some e => e.targetOff | none => 0
    let disp : Int := (targetOff : Int) - ((callPc + 5 : Nat) : Int)
    argBs ++ [0xe8] ++ i32le disp ++ storeSlotBytes .rax dst
  | .ifNz cond t e, pc =>
    let thenLen := stmtByteLen t
    let elseLen := stmtByteLen e
    let hdr := loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++ i32le (thenLen + 5 : Nat)
    let tBs := emitStmtBytes linkTable t (pc + hdr.length)
    let jmpBs := [0xe9] ++ i32le (elseLen : Nat)
    let eBs := emitStmtBytes linkTable e (pc + hdr.length + tBs.length + jmpBs.length)
    hdr ++ tBs ++ jmpBs ++ eBs
  | .forLoop countSlot iterSlot body, pc =>
    let bodyLen := stmtByteLen body
    let hdr := [0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
               loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
               [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (bodyLen + 24 : Nat)
    let bBs := emitStmtBytes linkTable body (pc + hdr.length)
    let backDisp : Int := -((bodyLen + 49 : Nat) : Int)
    let latch := loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
                 storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le backDisp
    hdr ++ bBs ++ latch
  | .pair s1 s2, pc =>
    let b1 := emitStmtBytes linkTable s1 pc
    b1 ++ emitStmtBytes linkTable s2 (pc + b1.length)

def emitScalarCallProg (prog : ScalarCallProg) (linkTable : List LinkEntry) : List UInt8 :=
  let pro := prologueBytes prog.frameBytes
  let bodyBs := emitStmtBytes linkTable prog.body pro.length
  pro ++ bodyBs ++ epilogueBytes prog.retSlot prog.frameBytes

/-- Split any flat `List UInt8` into `≤ 64`-byte chunks (`(chunkBytes64 bs).flatten = bs`). -/
def chunkBytesAux (n : Nat) : Nat → List UInt8 → List (List UInt8)
  | _, [] => []
  | 0, bs => [bs]
  | fuel + 1, bs => bs.take n :: chunkBytesAux n fuel (bs.drop n)

def chunkBytes64 (bs : List UInt8) : List (List UInt8) :=
  chunkBytesAux 64 (bs.length / 64 + 1) bs

/-! ### Stack-Slot Non-Aliasing & Per-Instruction Execution Helpers -/

/-- Local stack-frame correspondence: every **definitely initialized** slot `s < numSlots`
with `s ∈ defInit` holds `env s` at `[rsp + 8*s]`. Unwritten slots `s ∉ defInit` are completely
unconstrained (allowing arbitrary pre-existing garbage bytes in `stackMem0`!). -/
def FrameMatches (numSlots : Nat) (defInit : List Nat) (rsp : BitVec 64) (stackMem : Mem) (env : SlotEnv) : Prop :=
  ∀ s : Nat, s < numSlots → s ∈ defInit → readU64 stackMem (rsp + BitVec.ofNat 64 (8 * s)) = env s

private theorem frameMatches_mono {numSlots : Nat} {d1 d2 : List Nat} {rsp : BitVec 64}
    {stackMem : Mem} {env : SlotEnv}
    (hsub : ∀ s ∈ d2, s ∈ d1)
    (hf : FrameMatches numSlots d1 rsp stackMem env) :
    FrameMatches numSlots d2 rsp stackMem env :=
  fun s hs hmem => hf s hs (hsub s hmem)

private theorem bv64_add_off_ne {rsp : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hne : a ≠ b) :
    rsp + BitVec.ofNat 64 a ≠ rsp + BitVec.ofNat 64 b := by
  intro heq
  have hsub : (rsp + BitVec.ofNat 64 a) - rsp = (rsp + BitVec.ofNat 64 b) - rsp :=
    congrArg (· - rsp) heq
  rw [BitVec.add_comm rsp, BitVec.add_sub_cancel, BitVec.add_comm rsp, BitVec.add_sub_cancel] at hsub
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat] at hnat
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  exact hne hnat

private theorem writeU8Bv_read_ne (m : Mem) (p q : BitVec 64) (v : BitVec 8) (hne : p ≠ q) :
    writeU8Bv m p v q = m q := by
  unfold writeU8Bv writeU8
  have hf : (q == p) = false := beq_false_of_ne (Ne.symm hne)
  simp [hf]

private theorem writeU64_read_byte_ne (m : Mem) (p q : BitVec 64) (v : BitVec 64)
    (h0 : p + 0#64 ≠ q) (h1 : p + 1#64 ≠ q) (h2 : p + 2#64 ≠ q) (h3 : p + 3#64 ≠ q)
    (h4 : p + 4#64 ≠ q) (h5 : p + 5#64 ≠ q) (h6 : p + 6#64 ≠ q) (h7 : p + 7#64 ≠ q) :
    writeU64 m p v q = m q := by
  unfold writeU64
  rw [writeU8Bv_read_ne _ _ q _ h7, writeU8Bv_read_ne _ _ q _ h6,
      writeU8Bv_read_ne _ _ q _ h5, writeU8Bv_read_ne _ _ q _ h4,
      writeU8Bv_read_ne _ _ q _ h3, writeU8Bv_read_ne _ _ q _ h2,
      writeU8Bv_read_ne _ _ q _ h1, writeU8Bv_read_ne _ _ q _ (by simpa using h0)]

private theorem readU64_writeU64_slot_ne (m : Mem) (rsp : BitVec 64) (s1 s2 : Nat) (v : BitVec 64)
    (h1 : 8 * s1 + 8 < 2 ^ 32) (h2 : 8 * s2 + 8 < 2 ^ 32) (hne : s1 ≠ s2) :
    readU64 (writeU64 m (rsp + BitVec.ofNat 64 (8 * s1)) v) (rsp + BitVec.ofNat 64 (8 * s2)) =
      readU64 m (rsp + BitVec.ofNat 64 (8 * s2)) := by
  have hbyte : ∀ j : Nat, j < 8 →
      writeU64 m (rsp + BitVec.ofNat 64 (8 * s1)) v (rsp + BitVec.ofNat 64 (8 * s2) + BitVec.ofNat 64 j) =
      m (rsp + BitVec.ofNat 64 (8 * s2) + BitVec.ofNat 64 j) := by
    intro j hj
    have hne_k : ∀ k : Nat, k < 8 →
        rsp + BitVec.ofNat 64 (8 * s1) + BitVec.ofNat 64 k ≠
        rsp + BitVec.ofNat 64 (8 * s2) + BitVec.ofNat 64 j := by
      intro k hk
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact bv64_add_off_ne (by omega) (by omega) (by omega)
    exact writeU64_read_byte_ne m _ _ v
      (hne_k 0 (by omega)) (hne_k 1 (by omega)) (hne_k 2 (by omega)) (hne_k 3 (by omega))
      (hne_k 4 (by omega)) (hne_k 5 (by omega)) (hne_k 6 (by omega)) (hne_k 7 (by omega))
  unfold readU64
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  have b4 := hbyte 4 (by omega)
  have b5 := hbyte 5 (by omega)
  have b6 := hbyte 6 (by omega)
  have b7 := hbyte 7 (by omega)
  simp only [BitVec.add_zero] at b0
  rw [b0, b1, b2, b3, b4, b5, b6, b7]

/-- Pure-kernel `readU64 (writeU64 m p v) p = v` with ZERO `bv_decide` native axioms! -/
private theorem readU64_writeU64_same_pure (m : Mem) (p v : BitVec 64) :
    readU64 (writeU64 m p v) p = v := by
  have hne : ∀ (a b : Nat), a < 8 → b < 8 → a ≠ b →
      ((p + BitVec.ofNat 64 a) == (p + BitVec.ofNat 64 b)) = false :=
    fun a b ha hb hab => beq_false_of_ne (bv64_add_off_ne (by omega) (by omega) hab)
  have hne0 : ∀ (b : Nat), 0 < b → b < 8 → (p == (p + BitVec.ofNat 64 b)) = false := by
    intro b hb0 hb8
    simpa [BitVec.add_zero] using hne 0 b (by omega) hb8 (by omega)
  have hb0 : (writeU64 m p v p).toBitVec = BitVec.extractLsb' 0 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne0 7 (by omega) (by omega), hne0 6 (by omega) (by omega), hne0 5 (by omega) (by omega),
      hne0 4 (by omega) (by omega), hne0 3 (by omega) (by omega), hne0 2 (by omega) (by omega),
      hne0 1 (by omega) (by omega), beq_self_eq_true, Bool.cond_false, Bool.cond_true,
      UInt8.toBitVec_ofBitVec]
  have hb1 : (writeU64 m p v (p + 1#64)).toBitVec = BitVec.extractLsb' 8 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 1 7 (by omega) (by omega) (by omega), hne 1 6 (by omega) (by omega) (by omega),
      hne 1 5 (by omega) (by omega) (by omega), hne 1 4 (by omega) (by omega) (by omega),
      hne 1 3 (by omega) (by omega) (by omega), hne 1 2 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb2 : (writeU64 m p v (p + 2#64)).toBitVec = BitVec.extractLsb' 16 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 2 7 (by omega) (by omega) (by omega), hne 2 6 (by omega) (by omega) (by omega),
      hne 2 5 (by omega) (by omega) (by omega), hne 2 4 (by omega) (by omega) (by omega),
      hne 2 3 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb3 : (writeU64 m p v (p + 3#64)).toBitVec = BitVec.extractLsb' 24 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 3 7 (by omega) (by omega) (by omega), hne 3 6 (by omega) (by omega) (by omega),
      hne 3 5 (by omega) (by omega) (by omega), hne 3 4 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb4 : (writeU64 m p v (p + 4#64)).toBitVec = BitVec.extractLsb' 32 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 4 7 (by omega) (by omega) (by omega), hne 4 6 (by omega) (by omega) (by omega),
      hne 4 5 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb5 : (writeU64 m p v (p + 5#64)).toBitVec = BitVec.extractLsb' 40 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 5 7 (by omega) (by omega) (by omega), hne 5 6 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb6 : (writeU64 m p v (p + 6#64)).toBitVec = BitVec.extractLsb' 48 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      hne 6 7 (by omega) (by omega) (by omega),
      beq_self_eq_true, Bool.cond_false, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  have hb7 : (writeU64 m p v (p + 7#64)).toBitVec = BitVec.extractLsb' 56 8 v := by
    simp only [writeU64, writeU8Bv, writeU8,
      beq_self_eq_true, Bool.cond_true, UInt8.toBitVec_ofBitVec]
  unfold readU64
  rw [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    hi, decide_true, Bool.true_and, Nat.zero_add]
  have hbyteTerm : ∀ (k : Nat), k < 64 →
      (BitVec.zeroExtend 64 (BitVec.extractLsb' k 8 v) <<< BitVec.ofNat 64 k).getLsbD i =
      if k ≤ i ∧ i < k + 8 then v.getLsbD i else false := by
    intro k hk
    have hlt : k < 2 ^ 64 := by omega
    simp only [HShiftLeft.hShiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    by_cases hki : k ≤ i ∧ i < k + 8
    · have h1 : decide (i < k) = false := decide_eq_false (by omega)
      have h2 : decide (i - k < 8) = true := decide_eq_true (by omega)
      have h3 : k + (i - k) = i := by omega
      simp [hki, h1, h2, h3, hi]
    · simp only [hki, ↓reduceIte]
      by_cases hlt' : i < k
      · simp [decide_eq_true hlt']
      · have h2 : decide (i - k < 8) = false := decide_eq_false (by omega)
        simp [h2]
  rw [hbyteTerm 8 (by omega), hbyteTerm 16 (by omega), hbyteTerm 24 (by omega),
      hbyteTerm 32 (by omega), hbyteTerm 40 (by omega), hbyteTerm 48 (by omega),
      hbyteTerm 56 (by omega)]
  by_cases h0 : i < 8
  · simp [h0, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
      show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
      show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega,
      show ¬(56 ≤ i ∧ i < 64) by omega]
  · simp only [h0, decide_false, Bool.false_and, Bool.false_or]
    have hcases : (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
        (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
    rcases hcases with hc | hc | hc | hc | hc | hc | hc
    · simp [hc, show ¬(16 ≤ i ∧ i < 24) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
        show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(24 ≤ i ∧ i < 32) by omega,
        show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(32 ≤ i ∧ i < 40) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(40 ≤ i ∧ i < 48) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(48 ≤ i ∧ i < 56) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(56 ≤ i ∧ i < 64) by omega]
    · simp [hc, show ¬(8 ≤ i ∧ i < 16) by omega, show ¬(16 ≤ i ∧ i < 24) by omega,
        show ¬(24 ≤ i ∧ i < 32) by omega, show ¬(32 ≤ i ∧ i < 40) by omega,
        show ¬(40 ≤ i ∧ i < 48) by omega, show ¬(48 ≤ i ∧ i < 56) by omega]

private theorem frameMatches_update {numSlots : Nat} {defInit : List Nat} {rsp : BitVec 64} {stackMem : Mem}
    {env : SlotEnv} {dst : Nat} {v : BitVec 64}
    (hf : FrameMatches numSlots defInit rsp stackMem env)
    (hdst : dst < numSlots) (hbound : 8 * numSlots < 2 ^ 32) :
    FrameMatches numSlots (addUniqueNat dst defInit) rsp
      (writeU64 stackMem (rsp + BitVec.ofNat 64 (8 * dst)) v)
      (updateSlot env dst v) := by
  intro s hs hmem
  by_cases heq : s = dst
  · subst heq
    simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
    exact readU64_writeU64_same_pure stackMem (rsp + BitVec.ofNat 64 (8 * s)) v
  · have hne : (s == dst) = false := beq_false_of_ne heq
    simp only [updateSlot, hne, Bool.false_eq_true, ↓reduceIte]
    rw [readU64_writeU64_slot_ne stackMem rsp dst s v (by omega) (by omega) (Ne.symm heq)]
    rcases mem_addUniqueNat.mp hmem with rfl | hmem'
    · exact absurd rfl heq
    · exact hf s hs hmem'

private theorem readU64_emptyMem (addr : BitVec 64) : readU64 emptyMem addr = 0#64 := by
  simp [readU64, emptyMem]

private theorem rsp_aligned_after_prologue (rsp0 : BitVec 64) (frameBytes : Nat)
    (halign : rsp0.toNat % 16 = 8) (hfr : frameBytes % 16 = 0) :
    (rsp0 - 8#64 - BitVec.ofNat 64 frameBytes).toNat % 16 = 0 := by
  have h1 : (rsp0 - 8#64).toNat = (2 ^ 64 - 8 + rsp0.toNat) % 2 ^ 64 := BitVec.toNat_sub rsp0 8#64
  have h2 : (rsp0 - 8#64 - BitVec.ofNat 64 frameBytes).toNat =
      (2 ^ 64 - (BitVec.ofNat 64 frameBytes).toNat + (rsp0 - 8#64).toNat) % 2 ^ 64 :=
    BitVec.toNat_sub (rsp0 - 8#64) (BitVec.ofNat 64 frameBytes)
  have h3 : (BitVec.ofNat 64 frameBytes).toNat = frameBytes % 2 ^ 64 := BitVec.toNat_ofNat frameBytes 64
  have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
  omega

/-- Per-instruction decode lemmas from `hasBytesAt` (factored flat for 8 MB `nanoda_bin` stack!). -/
private theorem decode_loadSlot {code : List UInt8} {pc : Nat} {r : SlotReg} {s : Nat}
    (hb : hasBytesAt code pc (loadSlotBytes r s)) (hs : 8 * s < 2 ^ 32) :
    decodeCallLinkAt code pc = some (.loadSlot r (8 * s), 8) := by
  unfold decodeCallLinkAt
  rw [hb]
  have hle := leBytesToU32_u32le (8 * s) hs
  have hmod : (BitVec.ofNat 32 (8 * s)).toNat = 8 * s := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  cases r <;>
    simp only [loadSlotBytes, u32le, List.cons_append, List.nil_append, decodeCallLinkBytes,
      decodeRexW, decodeRexW8B, hle, hmod]

private theorem decode_storeSlot {code : List UInt8} {pc : Nat} {r : SlotReg} {s : Nat}
    (hb : hasBytesAt code pc (storeSlotBytes r s)) (hs : 8 * s < 2 ^ 32) :
    decodeCallLinkAt code pc = some (.storeSlot r (8 * s), 8) := by
  unfold decodeCallLinkAt
  rw [hb]
  have hle := leBytesToU32_u32le (8 * s) hs
  have hmod : (BitVec.ofNat 32 (8 * s)).toNat = 8 * s := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
  cases r <;>
    simp only [storeSlotBytes, u32le, List.cons_append, List.nil_append, decodeCallLinkBytes,
      decodeRexW, decodeRexW89, hle, hmod]

private theorem decode_movabsRax {code : List UInt8} {pc : Nat} {imm : BitVec 64}
    (hb : hasBytesAt code pc ([0x48, 0xb8] ++ u64le imm)) :
    decodeCallLinkAt code pc = some (.movabsRax imm, 10) := by
  unfold decodeCallLinkAt
  rw [hb]
  simp only [u64le, List.cons_append, List.nil_append, decodeCallLinkBytes, decodeRexW,
    leBytesToU64_u64le imm]

private theorem decode_callRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0xe8] ++ i32le x)) :
    decodeCallLinkAt code pc = some (.callRel32 (BitVec.ofInt 32 x), 5) := by
  unfold decodeCallLinkAt
  rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeCallLinkBytes, hle, hbv]

private theorem decode_jmpRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0xe9] ++ i32le x)) :
    decodeCallLinkAt code pc = some (.jmpRel32 (BitVec.ofInt 32 x), 5) := by
  unfold decodeCallLinkAt
  rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeCallLinkBytes, hle, hbv]

private theorem decode_jeRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0x0f, 0x84] ++ i32le x)) :
    decodeCallLinkAt code pc = some (.jeRel32 (BitVec.ofInt 32 x), 6) := by
  unfold decodeCallLinkAt
  rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeCallLinkBytes, decode0F, hle, hbv]

private theorem decode_jaeRel32 {code : List UInt8} {pc : Nat} {x : Int}
    (hb : hasBytesAt code pc ([0x0f, 0x83] ++ i32le x)) :
    decodeCallLinkAt code pc = some (.jaeRel32 (BitVec.ofInt 32 x), 6) := by
  unfold decodeCallLinkAt
  rw [hb]
  have hv := (BitVec.ofInt 32 x).isLt
  have hle := leBytesToU32_u32le (BitVec.ofInt 32 x).toNat hv
  have hbv : BitVec.ofNat 32 (BitVec.ofInt 32 x).toNat = BitVec.ofInt 32 x :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv])
  simp only [i32le, u32le, List.cons_append, List.nil_append, decodeCallLinkBytes, decode0F, hle, hbv]

private theorem bv32_ofInt_toInt_exact (x : Int) (hlo : -(2 ^ 31 : Int) ≤ x) (hhi : x < 2 ^ 31) :
    (BitVec.ofInt 32 x).toInt = x := by
  rw [BitVec.toInt_ofInt]
  change x.bmod 4294967296 = x
  rw [Int.bmod]
  have hlo' : -2147483648 ≤ x := hlo
  have hhi' : x < 2147483648 := hhi
  omega

private theorem setcc_movzx_mask (old : BitVec 64) (b : Bool) :
    (((old &&& 0xffffffffffffff00#64) ||| (if b then 1#64 else 0#64)) &&& 0xff#64) =
      (if b then 1#64 else 0#64) := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
  have hz : (0xffffffffffffff00#64 &&& 0xff#64) = 0#64 := rfl
  rw [hz, BitVec.and_zero, BitVec.zero_or]
  cases b <;> rfl

private theorem exec_binOpCore {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {op : ScalarBinOp} {st : CallLinkState}
    (hrun : st.halted = false)
    (hb : hasBytesAt code st.pc (binOpCoreBytes op)) :
    ∃ steps st',
      ExecCallLink code linkEnv havoc steps st st' ∧
      steps ≤ binOpCoreSteps op ∧
      st'.rax = evalScalarBinOp op st.rax st.rcx ∧
      st'.pc = st.pc + (binOpCoreBytes op).length ∧
      st'.halted = false ∧
      st'.mem = st.mem ∧ st'.stackMem = st.stackMem ∧
      st'.rbx = st.rbx ∧ st'.rbp = st.rbp ∧
      st'.r12 = st.r12 ∧ st'.r13 = st.r13 ∧ st'.r14 = st.r14 ∧ st'.r15 = st.r15 ∧
      st'.rsp = st.rsp ∧ st'.rsp0 = st.rsp0 ∧
      st'.stackDepth = st.stackDepth ∧ st'.stackAlloc = st.stackAlloc ∧
      st'.stackLimit = st.stackLimit ∧ st'.maxStackUsed = st.maxStackUsed ∧
      st'.savedRbx = st.savedRbx ∧ st'.readable = st.readable ∧
      st'.writable = st.writable ∧ st'.retPc = st.retPc := by
  cases op with
  | add =>
    have hdec : decodeCallLinkAt code st.pc = some (.addRaxRcx, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.addRaxRcx hrun hdec), Nat.le_refl _, rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | sub =>
    have hdec : decodeCallLinkAt code st.pc = some (.subRaxRcx, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.subRaxRcx hrun hdec), Nat.le_refl _, rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | mul =>
    have hdec : decodeCallLinkAt code st.pc = some (.imulRaxRcx, 4) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.imulRaxRcx hrun hdec), Nat.le_refl _, rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | band =>
    have hdec : decodeCallLinkAt code st.pc = some (.andRaxRcx, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.andRaxRcx hrun hdec), Nat.le_refl _, rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bor =>
    have hdec : decodeCallLinkAt code st.pc = some (.orRaxRcx, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.orRaxRcx hrun hdec), Nat.le_refl _, rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | bxor =>
    have hdec : decodeCallLinkAt code st.pc = some (.xorRaxRcx, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.xorRaxRcx hrun hdec), Nat.le_refl _, rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | shl =>
    have hdec : decodeCallLinkAt code st.pc = some (.shlRaxCl, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.shlRaxCl hrun hdec), Nat.le_refl _, rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | shr =>
    have hdec : decodeCallLinkAt code st.pc = some (.shrRaxCl, 3) := by
      unfold decodeCallLinkAt; rw [hb]; rfl
    exact ⟨1, _, .single (.shrRaxCl hrun hdec), Nat.le_refl _, rfl, rfl, hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | eq =>
    have hsplit : hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x94, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) := hb
    rcases hasBytesAt_append.mp hsplit with ⟨hb1, hb23⟩
    rcases hasBytesAt_append.mp hb23 with ⟨hb2, hb3⟩
    dsimp only [List.length] at hb2 hb3
    have hd1 : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3) := by unfold decodeCallLinkAt; rw [hb1]; rfl
    have hd2 : decodeCallLinkAt code (st.pc + 3) = some (.seteAl, 3) := by unfold decodeCallLinkAt; rw [hb2]; rfl
    have hd3 : decodeCallLinkAt code (st.pc + 3 + 3) = some (.movzxRaxAl, 4) := by unfold decodeCallLinkAt; rw [hb3]; rfl
    have hstep := ExecCallLink.step (.cmpRaxRcx (linkEnv := linkEnv) (havoc := havoc) hrun hd1)
      (ExecCallLink.step (.seteAl hrun hd2) (.single (.movzxRaxAl hrun hd3)))
    refine ⟨3, _, hstep, Nat.le_refl _, ?_, by simp [binOpCoreBytes], hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [evalScalarBinOp, setcc_movzx_mask, cmpFlags64_zf]
  | ne =>
    have hsplit : hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x95, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) := hb
    rcases hasBytesAt_append.mp hsplit with ⟨hb1, hb23⟩
    rcases hasBytesAt_append.mp hb23 with ⟨hb2, hb3⟩
    dsimp only [List.length] at hb2 hb3
    have hd1 : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3) := by unfold decodeCallLinkAt; rw [hb1]; rfl
    have hd2 : decodeCallLinkAt code (st.pc + 3) = some (.setneAl, 3) := by unfold decodeCallLinkAt; rw [hb2]; rfl
    have hd3 : decodeCallLinkAt code (st.pc + 3 + 3) = some (.movzxRaxAl, 4) := by unfold decodeCallLinkAt; rw [hb3]; rfl
    have hstep := ExecCallLink.step (.cmpRaxRcx (linkEnv := linkEnv) (havoc := havoc) hrun hd1)
      (ExecCallLink.step (.setneAl hrun hd2) (.single (.movzxRaxAl hrun hd3)))
    refine ⟨3, _, hstep, Nat.le_refl _, ?_, by simp [binOpCoreBytes], hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [evalScalarBinOp, setcc_movzx_mask, cmpFlags64_zf, bne]
  | ult =>
    have hsplit : hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x92, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) := hb
    rcases hasBytesAt_append.mp hsplit with ⟨hb1, hb23⟩
    rcases hasBytesAt_append.mp hb23 with ⟨hb2, hb3⟩
    dsimp only [List.length] at hb2 hb3
    have hd1 : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3) := by unfold decodeCallLinkAt; rw [hb1]; rfl
    have hd2 : decodeCallLinkAt code (st.pc + 3) = some (.setbAl, 3) := by unfold decodeCallLinkAt; rw [hb2]; rfl
    have hd3 : decodeCallLinkAt code (st.pc + 3 + 3) = some (.movzxRaxAl, 4) := by unfold decodeCallLinkAt; rw [hb3]; rfl
    have hstep := ExecCallLink.step (.cmpRaxRcx (linkEnv := linkEnv) (havoc := havoc) hrun hd1)
      (ExecCallLink.step (.setbAl hrun hd2) (.single (.movzxRaxAl hrun hd3)))
    refine ⟨3, _, hstep, Nat.le_refl _, ?_, by simp [binOpCoreBytes], hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact setcc_movzx_mask st.rax (BitVec.ult st.rax st.rcx)
  | ule =>
    have hsplit : hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x96, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) := hb
    rcases hasBytesAt_append.mp hsplit with ⟨hb1, hb23⟩
    rcases hasBytesAt_append.mp hb23 with ⟨hb2, hb3⟩
    dsimp only [List.length] at hb2 hb3
    have hd1 : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3) := by unfold decodeCallLinkAt; rw [hb1]; rfl
    have hd2 : decodeCallLinkAt code (st.pc + 3) = some (.setbeAl, 3) := by unfold decodeCallLinkAt; rw [hb2]; rfl
    have hd3 : decodeCallLinkAt code (st.pc + 3 + 3) = some (.movzxRaxAl, 4) := by unfold decodeCallLinkAt; rw [hb3]; rfl
    have hstep := ExecCallLink.step (.cmpRaxRcx (linkEnv := linkEnv) (havoc := havoc) hrun hd1)
      (ExecCallLink.step (.setbeAl hrun hd2) (.single (.movzxRaxAl hrun hd3)))
    refine ⟨3, _, hstep, Nat.le_refl _, ?_, by simp [binOpCoreBytes], hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [evalScalarBinOp, setcc_movzx_mask, cmpFlags64_ule]
  | slt =>
    have hsplit : hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x9c, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) := hb
    rcases hasBytesAt_append.mp hsplit with ⟨hb1, hb23⟩
    rcases hasBytesAt_append.mp hb23 with ⟨hb2, hb3⟩
    dsimp only [List.length] at hb2 hb3
    have hd1 : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3) := by unfold decodeCallLinkAt; rw [hb1]; rfl
    have hd2 : decodeCallLinkAt code (st.pc + 3) = some (.setlAl, 3) := by unfold decodeCallLinkAt; rw [hb2]; rfl
    have hd3 : decodeCallLinkAt code (st.pc + 3 + 3) = some (.movzxRaxAl, 4) := by unfold decodeCallLinkAt; rw [hb3]; rfl
    have hstep := ExecCallLink.step (.cmpRaxRcx (linkEnv := linkEnv) (havoc := havoc) hrun hd1)
      (ExecCallLink.step (.setlAl hrun hd2) (.single (.movzxRaxAl hrun hd3)))
    refine ⟨3, _, hstep, Nat.le_refl _, ?_, by simp [binOpCoreBytes], hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [evalScalarBinOp, setcc_movzx_mask, cmpFlags64_sf_xor_of]
  | sle =>
    have hsplit : hasBytesAt code st.pc ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x9e, 0xc0] ++ [0x48, 0x0f, 0xb6, 0xc0])) := hb
    rcases hasBytesAt_append.mp hsplit with ⟨hb1, hb23⟩
    rcases hasBytesAt_append.mp hb23 with ⟨hb2, hb3⟩
    dsimp only [List.length] at hb2 hb3
    have hd1 : decodeCallLinkAt code st.pc = some (.cmpRaxRcx, 3) := by unfold decodeCallLinkAt; rw [hb1]; rfl
    have hd2 : decodeCallLinkAt code (st.pc + 3) = some (.setleAl, 3) := by unfold decodeCallLinkAt; rw [hb2]; rfl
    have hd3 : decodeCallLinkAt code (st.pc + 3 + 3) = some (.movzxRaxAl, 4) := by unfold decodeCallLinkAt; rw [hb3]; rfl
    have hstep := ExecCallLink.step (.cmpRaxRcx (linkEnv := linkEnv) (havoc := havoc) hrun hd1)
      (ExecCallLink.step (.setleAl hrun hd2) (.single (.movzxRaxAl hrun hd3)))
    refine ⟨3, _, hstep, Nat.le_refl _, ?_, by simp [binOpCoreBytes], hrun,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [evalScalarBinOp, setcc_movzx_mask, cmpFlags64_le_signed]

private theorem decode_loadCore {code : List UInt8} {pc : Nat} {w : LoadWidth}
    (hb : hasBytesAt code pc (loadCoreBytes w)) :
    decodeCallLinkAt code pc = some (.loadMem w, (loadCoreBytes w).length) := by
  unfold decodeCallLinkAt; rw [hb]
  cases w <;> rfl

/-- Helper for marshalling up to 4 call arguments from stack slots into `rdi, rsi, rdx, rcx`. -/
private theorem exec_validateCallArgs {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {numSlots frameBytes : Nat}
    (hfr_bound : 8 * numSlots ≤ frameBytes) (hfr_lt : frameBytes < 2 ^ 31) :
    ∀ (regs : List SlotReg) (args : List Nat) (defInit : List Nat)
      (cur curEnd : List UInt8) (rest restEnd : List (List UInt8)) (pc pcEnd : Nat)
      (st : CallLinkState) (env : SlotEnv),
      regs.Nodup →
      (∀ s ∈ args, s ∈ defInit) →
      CursorMatches code cur rest pc →
      validateCallArgs numSlots regs args cur rest pc = .ok curEnd restEnd pcEnd →
      st.halted = false → st.pc = pc → st.stackAlloc = frameBytes →
      FrameMatches numSlots defInit st.rsp st.stackMem env →
      ∃ steps st',
        ExecCallLink code linkEnv havoc steps st st' ∧
        steps ≤ args.length ∧
        CursorMatches code curEnd restEnd pcEnd ∧
        st'.pc = pcEnd ∧ st'.halted = false ∧
        (∀ (i : Nat) (r : SlotReg) (s : Nat), regs[i]? = some r → args[i]? = some s → getSlotReg st' r = env s) ∧
        (∀ r, r ∉ regs → getSlotReg st' r = getSlotReg st r) ∧
        st'.mem = st.mem ∧ st'.stackMem = st.stackMem ∧
        st'.rbx = st.rbx ∧ st'.rbp = st.rbp ∧
        st'.r12 = st.r12 ∧ st'.r13 = st.r13 ∧ st'.r14 = st.r14 ∧ st'.r15 = st.r15 ∧
        st'.rsp = st.rsp ∧ st'.rsp0 = st.rsp0 ∧
        st'.stackDepth = st.stackDepth ∧ st'.stackAlloc = st.stackAlloc ∧
        st'.stackLimit = st.stackLimit ∧ st'.maxStackUsed = st.maxStackUsed ∧
        st'.savedRbx = st.savedRbx ∧ st'.readable = st.readable ∧
        st'.writable = st.writable ∧ st'.retPc = st.retPc := by
  intro regs
  induction regs with
  | nil =>
    intro args defInit cur curEnd rest restEnd pc pcEnd st env _ _ hm hv hrun hpc halloc hf
    cases args with
    | nil =>
      simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
      rcases hv with ⟨rfl, rfl, rfl⟩
      exact ⟨0, st, .zero st, Nat.le_refl _, hm, hpc, hrun,
        fun i r s hr => by simp at hr, fun _ _ => rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons _ _ => simp [validateCallArgs] at hv
  | cons r rs ih =>
    intro args defInit cur curEnd rest restEnd pc pcEnd st env hnodup hargs_def hm hv hrun hpc halloc hf
    cases args with
    | nil =>
      simp only [validateCallArgs, ScanResPc.ok.injEq] at hv
      rcases hv with ⟨rfl, rfl, rfl⟩
      exact ⟨0, st, .zero st, Nat.le_refl _, hm, hpc, hrun,
        fun i _ _ _ ha => by simp at ha, fun _ _ => rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons s ss =>
      simp only [validateCallArgs] at hv
      split at hv
      · rename_i hs_lt
        cases hcon : consumeBytesAt (loadSlotBytes r s) cur rest pc with
        | err => rw [hcon] at hv; cases hv
        | ok cur1 rest1 pc1 =>
          rw [hcon] at hv
          rcases cursorMatches_consumeAt hm hcon with ⟨hb, hm1, hpc1, _⟩
          have hdec : decodeCallLinkAt code st.pc = some (.loadSlot r (8 * s), 8) := by
            rw [hpc]; exact decode_loadSlot hb (by omega)
          have hstep1 : StepCallLink code linkEnv havoc st
              { setSlotReg st r (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * s))) with
                pc := st.pc + 8 } :=
            .loadSlot hrun hdec (by omega)
          let st1 := { setSlotReg st r (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * s))) with
                       pc := st.pc + 8 }
          have hst1_pc : st1.pc = pc1 := by
            have hlen : (loadSlotBytes r s).length = 8 := by cases r <;> rfl
            simp only [st1, hpc, hpc1, hlen]
          have hst1_run : st1.halted = false := by cases r <;> exact hrun
          have hst1_alloc : st1.stackAlloc = frameBytes := by cases r <;> exact halloc
          have hst1_fm : FrameMatches numSlots defInit st1.rsp st1.stackMem env := by
            cases r <;> exact hf
          have hnodup_rs : rs.Nodup := (List.nodup_cons.mp hnodup).2
          have hr_not_rs : r ∉ rs := (List.nodup_cons.mp hnodup).1
          have hs_def : s ∈ defInit := hargs_def s (List.mem_cons_self ..)
          have hss_def : ∀ x ∈ ss, x ∈ defInit := fun x hx => hargs_def x (List.mem_cons_of_mem _ hx)
          rcases ih ss defInit cur1 curEnd rest1 restEnd pc1 pcEnd st1 env hnodup_rs hss_def hm1 hv hst1_run hst1_pc hst1_alloc hst1_fm with
            ⟨steps2, st', hex2, hsteps2, hmEnd, hpcEnd, hrunEnd, hargs2, hpres2,
             hmem2, hsmem2, hrbx2, hrbp2, hr12_2, hr13_2, hr14_2, hr15_2,
             hrsp2, hrsp0_2, hsd2, hsa2, hsl2, hms2, hsr2, hrd2, hwr2, hret2⟩
          refine ⟨steps2 + 1, st', .step hstep1 hex2, Nat.succ_le_succ hsteps2, hmEnd, hpcEnd, hrunEnd, ?_, ?_, ?_, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i r' s' hr' hs'
            cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hr' hs'
              subst hr'; subst hs'
              rw [hpres2 r hr_not_rs]
              have hget_st1 : getSlotReg st1 r = readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * s)) := by
                cases r <;> rfl
              rw [hget_st1, hf s hs_lt hs_def]
            | succ j =>
              exact hargs2 j r' s' hr' hs'
          · intro r' hr'_not
            have hne : r' ≠ r := fun heq => hr'_not (heq ▸ List.mem_cons_self ..)
            have hnot_rs : r' ∉ rs := fun hm' => hr'_not (List.mem_cons_of_mem _ hm')
            rw [hpres2 r' hnot_rs]
            cases r <;> cases r' <;> first | exact absurd rfl hne | rfl
          · exact hmem2.trans (by cases r <;> rfl)
          · exact hsmem2.trans (by cases r <;> rfl)
          · exact hrbx2.trans (by cases r <;> rfl)
          · exact hrbp2.trans (by cases r <;> rfl)
          · exact hr12_2.trans (by cases r <;> rfl)
          · exact hr13_2.trans (by cases r <;> rfl)
          · exact hr14_2.trans (by cases r <;> rfl)
          · exact hr15_2.trans (by cases r <;> rfl)
          · exact hrsp2.trans (by cases r <;> rfl)
          · exact hrsp0_2.trans (by cases r <;> rfl)
          · exact hsd2.trans (by cases r <;> rfl)
          · exact hsa2.trans (by cases r <;> rfl)
          · exact hsl2.trans (by cases r <;> rfl)
          · exact hms2.trans (by cases r <;> rfl)
          · exact hsr2.trans (by cases r <;> rfl)
          · exact hrd2.trans (by cases r <;> rfl)
          · exact hwr2.trans (by cases r <;> rfl)
          · exact hret2.trans (by cases r <;> rfl)
      · cases hv

private theorem validateCallArgs_pc (numSlots : Nat) :
    ∀ (regs : List SlotReg) (args : List Nat)
      (cur curEnd : List UInt8) (rest restEnd : List (List UInt8)) (pc pcEnd : Nat),
      validateCallArgs numSlots regs args cur rest pc = .ok curEnd restEnd pcEnd →
      pcEnd = pc + 8 * args.length := by
  intro regs
  induction regs with
  | nil =>
    intro args cur curEnd rest restEnd pc pcEnd h
    cases args with
    | nil => simp only [validateCallArgs, ScanResPc.ok.injEq] at h; rcases h with ⟨_, _, rfl⟩; simp
    | cons _ _ => simp [validateCallArgs] at h
  | cons r rs ih =>
    intro args cur curEnd rest restEnd pc pcEnd h
    cases args with
    | nil => simp only [validateCallArgs, ScanResPc.ok.injEq] at h; rcases h with ⟨_, _, rfl⟩; simp
    | cons s ss =>
      simp only [validateCallArgs] at h
      split at h
      · cases hcon : consumeBytesAt (loadSlotBytes r s) cur rest pc with
        | err => rw [hcon] at h; cases h
        | ok cur1 rest1 pc1 =>
          rw [hcon] at h
          have hpc1 := (consumeBytesAt_sound (loadSlotBytes r s) cur rest pc cur1 rest1 pc1 hcon).1
          have hlen : (loadSlotBytes r s).length = 8 := by cases r <;> rfl
          have hpc2 := ih ss cur1 curEnd rest1 restEnd pc1 pcEnd h
          simp only [List.length_cons, hpc2, hpc1, hlen]; omega
      · cases h

private theorem validateStmt_pc_exact (numSlots : Nat) (linkTable : List LinkEntry) :
    ∀ (stmt : ScalarCallStmt) (cur curEnd : List UInt8) (rest restEnd : List (List UInt8)) (pc pcEnd : Nat),
      validateStmt numSlots linkTable stmt cur rest pc = .ok curEnd restEnd pcEnd →
      pcEnd = pc + stmtByteLen stmt := by
  intro stmt
  induction stmt with
  | nop =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt, ScanResPc.ok.injEq] at h; rcases h with ⟨_, _, rfl⟩; simp [stmtByteLen]
  | setConst dst imm =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · have hpc := (consumeBytesAt_sound _ cur rest pc curEnd restEnd pcEnd h).1
      have hlen : ([0x48, 0xb8] ++ u64le imm ++ storeSlotBytes .rax dst).length = 18 := rfl
      simp [stmtByteLen, hpc]
    · cases h
  | copy dst src =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · have hpc := (consumeBytesAt_sound _ cur rest pc curEnd restEnd pcEnd h).1
      have hlen : (loadSlotBytes .rax src ++ storeSlotBytes .rax dst).length = 16 := rfl
      simp [stmtByteLen, hpc]
    · cases h
  | binOp op dst lhs rhs =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · have hpc := (consumeBytesAt_sound _ cur rest pc curEnd restEnd pcEnd h).1
      have h1 : (loadSlotBytes .rax lhs).length = 8 := rfl
      have h2 : (loadSlotBytes .rcx rhs).length = 8 := rfl
      have h3 : (storeSlotBytes .rax dst).length = 8 := rfl
      simp only [stmtByteLen, hpc, List.length_append, h1, h2, h3]
    · cases h
  | load w dst base idx =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · have hpc := (consumeBytesAt_sound _ cur rest pc curEnd restEnd pcEnd h).1
      have h1 : (loadSlotBytes .rdi base).length = 8 := rfl
      have h2 : (loadSlotBytes .rcx idx).length = 8 := rfl
      have h3 : (storeSlotBytes .rax dst).length = 8 := rfl
      simp only [stmtByteLen, hpc, List.length_append, h1, h2, h3]
    · cases h
  | call dst calleeIdx calleeHash args =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · cases hget : linkTable[calleeIdx]? with
      | none => rw [hget] at h; simp at h
      | some e =>
        rw [hget] at h; simp only at h
        by_cases hhc : (e.contract.fnHash == calleeHash && e.contract.arity == args.length) = true
        · simp only [hhc, ↓reduceIte] at h
          cases hma : validateCallArgs numSlots callArgRegs args cur rest pc with
          | err => rw [hma] at h; simp at h
          | ok cur1 rest1 pc1 =>
            rw [hma] at h; simp only at h
            by_cases hc1_lt : pc1 + 5 < 2 ^ 31
            · simp only [hc1_lt, ↓reduceIte] at h
              have hpc1 := validateCallArgs_pc numSlots callArgRegs args cur cur1 rest rest1 pc pc1 hma
              have hpc2 := (consumeBytesAt_sound _ cur1 rest1 pc1 curEnd restEnd pcEnd h).1
              have hlen : ([0xe8] ++ i32le ((e.targetOff : Int) - ((pc1 + 5 : Nat) : Int)) ++
                  storeSlotBytes .rax dst).length = 13 := rfl
              rw [hlen] at hpc2
              simp only [stmtByteLen, hpc2, hpc1]
              omega
            · simp only [hc1_lt, ↓reduceIte] at h; cases h
        · simp only [hhc] at h; cases h
    · cases h
  | ifNz cond t e iht ihe =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · split at h
      · cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at h; simp at h
        | ok cur1 rest1 pc1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : validateStmt numSlots linkTable t cur1 rest1 pc1 with
          | err => rw [h2] at h; simp at h
          | ok cur2 rest2 pc2 =>
            rw [h2] at h; dsimp only at h; split at h
            · cases h3 : consumeBytesAt _ cur2 rest2 pc2 with
              | err => rw [h3] at h; simp at h
              | ok cur3 rest3 pc3 =>
                rw [h3] at h; dsimp only at h
                cases h4 : validateStmt numSlots linkTable e cur3 rest3 pc3 with
                | err => rw [h4] at h; simp at h
                | ok cur4 rest4 pc4 =>
                  rw [h4] at h; dsimp only at h; split at h
                  · simp only [ScanResPc.ok.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    have hp1 := (consumeBytesAt_sound _ cur rest pc cur1 rest1 pc1 h1).1
                    have hp2 := iht cur1 cur2 rest1 rest2 pc1 pc2 h2
                    have hp3 := (consumeBytesAt_sound _ cur2 rest2 pc2 cur3 rest3 pc3 h3).1
                    have hp4 := ihe cur3 cur4 rest3 rest4 pc3 pc4 h4
                    have hl1 : (loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++
                        i32le (stmtByteLen t + 5 : Nat)).length = 17 := rfl
                    have hl3 : ([0xe9] ++ i32le (stmtByteLen e : Nat)).length = 5 := rfl
                    simp only [stmtByteLen, hp4, hp3, hp2, hp1, hl1, hl3]; omega
                  · cases h
            · cases h
      · cases h
    · cases h
  | forLoop countSlot iterSlot body ihb =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h; split at h
    · split at h
      · cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at h; simp at h
        | ok cur1 rest1 pc1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : validateStmt numSlots linkTable body cur1 rest1 pc1 with
          | err => rw [h2] at h; simp at h
          | ok cur2 rest2 pc2 =>
            rw [h2] at h; dsimp only at h; split at h
            · have hp1 := (consumeBytesAt_sound _ cur rest pc cur1 rest1 pc1 h1).1
              have hp2 := ihb cur1 cur2 rest1 rest2 pc1 pc2 h2
              have hp3 := (consumeBytesAt_sound _ cur2 rest2 pc2 curEnd restEnd pcEnd h).1
              have hl1 : ([0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
                  loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
                  [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (stmtByteLen body + 24 : Nat)).length = 35 := rfl
              have hl3 : (loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
                  storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le (-((stmtByteLen body + 49 : Nat) : Int))).length = 24 := rfl
              simp only [stmtByteLen, hp3, hp2, hp1, hl1, hl3]; omega
            · cases h
      · cases h
    · cases h
  | pair s1 s2 ih1 ih2 =>
    intro cur curEnd rest restEnd pc pcEnd h
    simp only [validateStmt] at h
    cases h1 : validateStmt numSlots linkTable s1 cur rest pc with
    | err => rw [h1] at h; cases h
    | ok cur1 rest1 pc1 =>
      rw [h1] at h
      have hp1 := ih1 cur cur1 rest rest1 pc pc1 h1
      have hp2 := ih2 cur1 curEnd rest1 restEnd pc1 pcEnd h
      simp only [stmtByteLen, hp2, hp1]; omega

private theorem validateStmt_cursor_mono {code : List UInt8} {numSlots : Nat}
    {linkTable : List LinkEntry} :
    ∀ (stmt : ScalarCallStmt) (cur curEnd : List UInt8) (rest restEnd : List (List UInt8)) (pc pcEnd : Nat),
      CursorMatches code cur rest pc →
      validateStmt numSlots linkTable stmt cur rest pc = .ok curEnd restEnd pcEnd →
      CursorMatches code curEnd restEnd pcEnd := by
  intro stmt
  induction stmt with
  | nop =>
    intro cur curEnd rest restEnd pc pcEnd hm h
    simp only [validateStmt, ScanResPc.ok.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact hm
  | setConst _ _ => intro cur curEnd rest restEnd pc pcEnd hm h; simp only [validateStmt] at h; split at h; exact (cursorMatches_consumeAt hm h).2.1; cases h
  | copy _ _ => intro cur curEnd rest restEnd pc pcEnd hm h; simp only [validateStmt] at h; split at h; exact (cursorMatches_consumeAt hm h).2.1; cases h
  | binOp _ _ _ _ => intro cur curEnd rest restEnd pc pcEnd hm h; simp only [validateStmt] at h; split at h; exact (cursorMatches_consumeAt hm h).2.1; cases h
  | load _ _ _ _ => intro cur curEnd rest restEnd pc pcEnd hm h; simp only [validateStmt] at h; split at h; exact (cursorMatches_consumeAt hm h).2.1; cases h
  | call _ calleeIdx calleeHash args =>
    intro cur curEnd rest restEnd pc pcEnd hm h
    simp only [validateStmt] at h; split at h
    · cases hget : linkTable[calleeIdx]? with
      | none => rw [hget] at h; simp at h
      | some e =>
        rw [hget] at h; simp only at h
        by_cases hhc : (e.contract.fnHash == calleeHash && e.contract.arity == args.length) = true
        · simp only [hhc, ↓reduceIte] at h
          cases hma : validateCallArgs numSlots callArgRegs args cur rest pc with
          | err => rw [hma] at h; simp at h
          | ok cur1 rest1 pc1 =>
            rw [hma] at h; simp only at h
            by_cases hc1_lt : pc1 + 5 < 2 ^ 31
            · simp only [hc1_lt, ↓reduceIte] at h
              have hm1 : CursorMatches code cur1 rest1 pc1 := by
                have aux : ∀ regs as c0 c0' r0 r0' p0 p0', CursorMatches code c0 r0 p0 →
                    validateCallArgs numSlots regs as c0 r0 p0 = .ok c0' r0' p0' →
                    CursorMatches code c0' r0' p0' := by
                  intro regs
                  induction regs with
                  | nil => intro as c0 c0' r0 r0' p0 p0' hm0 h0; cases as <;> simp_all [validateCallArgs]
                  | cons r rs ih =>
                    intro as c0 c0' r0 r0' p0 p0' hm0 h0
                    cases as with
                    | nil => simp only [validateCallArgs, ScanResPc.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl, rfl⟩; exact hm0
                    | cons s ss =>
                      simp only [validateCallArgs] at h0; split at h0
                      · cases hc : consumeBytesAt _ c0 r0 p0 with
                        | err => rw [hc] at h0; simp at h0
                        | ok cm rm pm => rw [hc] at h0; exact ih ss cm c0' rm r0' pm p0' (cursorMatches_consumeAt hm0 hc).2.1 h0
                      · cases h0
                exact aux callArgRegs args cur cur1 rest rest1 pc pc1 hm hma
              exact (cursorMatches_consumeAt hm1 h).2.1
            · simp only [hc1_lt, ↓reduceIte] at h; cases h
        · simp only [hhc] at h; cases h
    · cases h
  | ifNz _ t e iht ihe =>
    intro cur curEnd rest restEnd pc pcEnd hm h
    simp only [validateStmt] at h; split at h
    · split at h
      · cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at h; simp at h
        | ok cur1 rest1 pc1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : validateStmt numSlots linkTable t cur1 rest1 pc1 with
          | err => rw [h2] at h; simp at h
          | ok cur2 rest2 pc2 =>
            rw [h2] at h; dsimp only at h; split at h
            · cases h3 : consumeBytesAt _ cur2 rest2 pc2 with
              | err => rw [h3] at h; simp at h
              | ok cur3 rest3 pc3 =>
                rw [h3] at h; dsimp only at h
                cases h4 : validateStmt numSlots linkTable e cur3 rest3 pc3 with
                | err => rw [h4] at h; simp at h
                | ok cur4 rest4 pc4 =>
                  rw [h4] at h; dsimp only at h; split at h
                  · simp only [ScanResPc.ok.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    exact ihe cur3 cur4 rest3 rest4 pc3 pc4
                      (cursorMatches_consumeAt (iht cur1 cur2 rest1 rest2 pc1 pc2 (cursorMatches_consumeAt hm h1).2.1 h2) h3).2.1 h4
                  · cases h
            · cases h
      · cases h
    · cases h
  | forLoop _ _ body ihb =>
    intro cur curEnd rest restEnd pc pcEnd hm h
    simp only [validateStmt] at h; split at h
    · split at h
      · cases h1 : consumeBytesAt _ cur rest pc with
        | err => rw [h1] at h; simp at h
        | ok cur1 rest1 pc1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : validateStmt numSlots linkTable body cur1 rest1 pc1 with
          | err => rw [h2] at h; simp at h
          | ok cur2 rest2 pc2 =>
            rw [h2] at h; dsimp only at h; split at h
            · exact (cursorMatches_consumeAt (ihb cur1 cur2 rest1 rest2 pc1 pc2 (cursorMatches_consumeAt hm h1).2.1 h2) h).2.1
            · cases h
      · cases h
    · cases h
  | pair s1 s2 ih1 ih2 =>
    intro cur curEnd rest restEnd pc pcEnd hm h
    simp only [validateStmt] at h
    cases h1 : validateStmt numSlots linkTable s1 cur rest pc with
    | err => rw [h1] at h; cases h
    | ok cur1 rest1 pc1 => rw [h1] at h; exact ih2 cur1 curEnd rest1 restEnd pc1 pcEnd (ih1 cur cur1 rest rest1 pc pc1 hm h1) h

/-- Structural preservation bundle for `validateStmt_sound` (keeps statement concise & flat). -/
structure StmtPostInv (numSlots : Nat) (defInit' : List Nat) (st st' : CallLinkState) (endPc : Nat)
    (env' : SlotEnv) (mem' : Mem) (callStack : Nat) : Prop where
  halted_false : st'.halted = false
  pc_eq        : st'.pc = endPc
  frame        : FrameMatches numSlots defInit' st'.rsp st'.stackMem env'
  mem_eq       : st'.mem = mem'
  rbx_eq       : st'.rbx = st.rbx
  rbp_eq       : st'.rbp = st.rbp
  r12_eq       : st'.r12 = st.r12
  r13_eq       : st'.r13 = st.r13
  r14_eq       : st'.r14 = st.r14
  r15_eq       : st'.r15 = st.r15
  rsp_eq       : st'.rsp = st.rsp
  rsp0_eq      : st'.rsp0 = st.rsp0
  depth_eq     : st'.stackDepth = st.stackDepth
  alloc_eq     : st'.stackAlloc = st.stackAlloc
  limit_eq     : st'.stackLimit = st.stackLimit
  saved_eq     : st'.savedRbx = st.savedRbx
  readable_eq  : st'.readable = st.readable
  writable_eq  : st'.writable = st.writable
  retPc_eq     : st'.retPc = st.retPc
  maxStack_le  : st'.maxStackUsed ≤ Nat.max st.maxStackUsed (st.stackDepth + callStack)

private theorem stepCallLink_none_lift {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {s0 s1 : CallLinkState}
    (h : StepCallLink code (fun _ => none) havoc s0 s1) :
    StepCallLink code linkEnv havoc s0 s1 ∧ stepCallCost code linkEnv s0 = 1 := by
  cases h with
  | pushRbx h1 h2 h3 => exact ⟨.pushRbx h1 h2 h3, by unfold stepCallCost; rw [h2]⟩
  | popRbx h1 h2 h3 h4 h5 => exact ⟨.popRbx h1 h2 h3 h4 h5, by unfold stepCallCost; rw [h2]⟩
  | subRspImm32 h1 h2 h3 => exact ⟨.subRspImm32 h1 h2 h3, by unfold stepCallCost; rw [h2]⟩
  | addRspImm32 h1 h2 h3 h4 => exact ⟨.addRspImm32 h1 h2 h3 h4, by unfold stepCallCost; rw [h2]⟩
  | loadSlot h1 h2 h3 => exact ⟨.loadSlot h1 h2 h3, by unfold stepCallCost; rw [h2]⟩
  | storeSlot h1 h2 h3 => exact ⟨.storeSlot h1 h2 h3, by unfold stepCallCost; rw [h2]⟩
  | movabsRax h1 h2 => exact ⟨.movabsRax h1 h2, by unfold stepCallCost; rw [h2]⟩
  | addRaxRcx h1 h2 => exact ⟨.addRaxRcx h1 h2, by unfold stepCallCost; rw [h2]⟩
  | subRaxRcx h1 h2 => exact ⟨.subRaxRcx h1 h2, by unfold stepCallCost; rw [h2]⟩
  | imulRaxRcx h1 h2 => exact ⟨.imulRaxRcx h1 h2, by unfold stepCallCost; rw [h2]⟩
  | andRaxRcx h1 h2 => exact ⟨.andRaxRcx h1 h2, by unfold stepCallCost; rw [h2]⟩
  | orRaxRcx h1 h2 => exact ⟨.orRaxRcx h1 h2, by unfold stepCallCost; rw [h2]⟩
  | xorRaxRcx h1 h2 => exact ⟨.xorRaxRcx h1 h2, by unfold stepCallCost; rw [h2]⟩
  | shlRaxCl h1 h2 => exact ⟨.shlRaxCl h1 h2, by unfold stepCallCost; rw [h2]⟩
  | shrRaxCl h1 h2 => exact ⟨.shrRaxCl h1 h2, by unfold stepCallCost; rw [h2]⟩
  | cmpRaxRcx h1 h2 => exact ⟨.cmpRaxRcx h1 h2, by unfold stepCallCost; rw [h2]⟩
  | seteAl h1 h2 => exact ⟨.seteAl h1 h2, by unfold stepCallCost; rw [h2]⟩
  | setneAl h1 h2 => exact ⟨.setneAl h1 h2, by unfold stepCallCost; rw [h2]⟩
  | setbAl h1 h2 => exact ⟨.setbAl h1 h2, by unfold stepCallCost; rw [h2]⟩
  | setbeAl h1 h2 => exact ⟨.setbeAl h1 h2, by unfold stepCallCost; rw [h2]⟩
  | setlAl h1 h2 => exact ⟨.setlAl h1 h2, by unfold stepCallCost; rw [h2]⟩
  | setleAl h1 h2 => exact ⟨.setleAl h1 h2, by unfold stepCallCost; rw [h2]⟩
  | movzxRaxAl h1 h2 => exact ⟨.movzxRaxAl h1 h2, by unfold stepCallCost; rw [h2]⟩
  | loadMem h1 h2 h3 => exact ⟨.loadMem h1 h2 h3, by unfold stepCallCost; rw [h2]⟩
  | testRaxRax h1 h2 => exact ⟨.testRaxRax h1 h2, by unfold stepCallCost; rw [h2]⟩
  | jeRel32 h1 h2 h3 => exact ⟨.jeRel32 h1 h2 h3, by unfold stepCallCost; rw [h2]⟩
  | jaeRel32 h1 h2 h3 => exact ⟨.jaeRel32 h1 h2 h3, by unfold stepCallCost; rw [h2]⟩
  | jmpRel32 h1 h2 h3 => exact ⟨.jmpRel32 h1 h2 h3, by unfold stepCallCost; rw [h2]⟩
  | callRel32 _ _ _ hlink _ _ _ => cases hlink
  | xorEaxEax h1 h2 => exact ⟨.xorEaxEax h1 h2, by unfold stepCallCost; rw [h2]⟩
  | incRax h1 h2 => exact ⟨.incRax h1 h2, by unfold stepCallCost; rw [h2]⟩
  | ret h1 h2 h3 h4 h5 => exact ⟨.ret h1 h2 h3 h4 h5, by unfold stepCallCost; rw [h2]⟩

private theorem execCallLink_none_to_cost {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {n : Nat} {s0 s1 : CallLinkState}
    (h : ExecCallLink code (fun _ => none) havoc n s0 s1) :
    ExecCallLinkCost code linkEnv havoc n n s0 s1 := by
  induction h with
  | zero st => exact .zero st
  | step hs _ ih =>
    rcases stepCallLink_none_lift (linkEnv := linkEnv) hs with ⟨hs', hcost⟩
    have hstep := ExecCallLinkCost.step hs' ih
    rw [hcost, Nat.add_comm 1 _] at hstep
    exact hstep

private theorem validateStmt_sound
    {code : List UInt8} {numSlots frameBytes : Nat} {linkTable : List LinkEntry}
    {havoc : Nat → CallerSavedHavoc}
    (hfr_bound : 8 * numSlots ≤ frameBytes)
    (hfr_lt : frameBytes < 2 ^ 31)
    (hwf : linkTableWellFormed linkTable = true) :
    ∀ (stmt : ScalarCallStmt) (defInit defInit' : List Nat)
      (curStart curEnd : List UInt8) (restStart restEnd : List (List UInt8)) (pcStart pcEnd : Nat)
      (st : CallLinkState) (env : SlotEnv),
      checkStmtDefInit defInit stmt = some defInit' →
      CursorMatches code curStart restStart pcStart →
      validateStmt numSlots linkTable stmt curStart restStart pcStart = .ok curEnd restEnd pcEnd →
      pcEnd < 2 ^ 31 →
      st.halted = false →
      st.pc = pcStart →
      st.rsp.toNat % 16 = 0 →
      st.stackAlloc = frameBytes →
      st.stackDepth + maxCalleeCallStack linkTable stmt ≤ st.stackLimit →
      FrameMatches numSlots defInit st.rsp st.stackMem env →
      StmtSafe linkTable st.readable st.writable stmt env st.mem →
      let res := evalScalarCallStmt linkTable stmt env st.mem
      ∃ steps totalSteps st',
        ExecCallLinkCost code (mkLinkEnv linkTable) havoc steps totalSteps st st' ∧
        steps ≤ evalStmtStepBound linkTable stmt env st.mem ∧
        totalSteps ≤ evalStmtInclusiveStepBound linkTable stmt env st.mem ∧
        CursorMatches code curEnd restEnd pcEnd ∧
        StmtPostInv numSlots defInit' st st' pcEnd res.1 res.2 (maxCalleeCallStack linkTable stmt) := by
  intro stmt
  induction stmt with
  | nop =>
    intro defInit defInit' curStart curEnd restStart restEnd pcStart pcEnd st env hdef hm hv _ hrun hpc _ _ _ hf _
    simp only [checkStmtDefInit, Option.some.injEq] at hdef; subst hdef
    simp only [validateStmt, ScanResPc.ok.injEq] at hv
    rcases hv with ⟨rfl, rfl, rfl⟩
    exact ⟨0, 0, st, .zero st, Nat.le_refl _, Nat.le_refl _, hm,
      ⟨hrun, hpc, hf, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       Nat.le_max_left _ _⟩⟩
  | setConst dst imm =>
    intro defInit defInit' curStart curEnd restStart restEnd pcStart pcEnd st env hdef hm hv _ hrun hpc _ halloc _ hf _
    simp only [checkStmtDefInit, Option.some.injEq] at hdef; subst hdef
    simp only [validateStmt] at hv
    split at hv
    · rename_i hdst
      rcases cursorMatches_consumeAt hm hv with ⟨hb, hmEnd, hpcEnd, _⟩
      rcases hasBytesAt_append.mp (by simpa [List.append_assoc] using hb :
          hasBytesAt code pcStart (([0x48, 0xb8] ++ u64le imm) ++ storeSlotBytes .rax dst)) with
        ⟨hb1, hb2⟩
      have hd1 : decodeCallLinkAt code st.pc = some (.movabsRax imm, 10) := by
        rw [hpc]; exact decode_movabsRax hb1
      have hlen1 : ([0x48, 0xb8] ++ u64le imm).length = 10 := rfl
      have hd2 : decodeCallLinkAt code (st.pc + 10) = some (.storeSlot .rax (8 * dst), 8) := by
        rw [hpc, ← hlen1]; exact decode_storeSlot hb2 (by omega)
      have hstep := execCallLink_none_to_cost (linkEnv := mkLinkEnv linkTable) <|
        ExecCallLink.step (.movabsRax (linkEnv := fun _ => none) (havoc := havoc) hrun hd1)
          (.single (.storeSlot hrun hd2 (by simp only [halloc]; omega)))
      refine ⟨2, 2, _, hstep, Nat.le_refl _, Nat.le_refl _, hmEnd,
        ⟨hrun, by simp [hpcEnd, hpc],
         frameMatches_update hf hdst (by omega), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_max_left _ _⟩⟩
    · cases hv
  | copy dst src =>
    intro defInit defInit' curStart curEnd restStart restEnd pcStart pcEnd st env hdef hm hv _ hrun hpc _ halloc _ hf _
    simp only [checkStmtDefInit] at hdef
    split at hdef
    · rename_i hsrc_c
      injection hdef with hdef; subst hdef
      have hsrc_def : src ∈ defInit := List.contains_iff_mem.mp hsrc_c
      simp only [validateStmt, Bool.and_eq_true, decide_eq_true_eq] at hv
      split at hv
      · rename_i hds
        rcases hds with ⟨hdst, hsrc⟩
        rcases cursorMatches_consumeAt hm hv with ⟨hb, hmEnd, hpcEnd, _⟩
        rcases hasBytesAt_append.mp hb with ⟨hb1, hb2⟩
        have hd1 : decodeCallLinkAt code st.pc = some (.loadSlot .rax (8 * src), 8) := by
          rw [hpc]; exact decode_loadSlot hb1 (by omega)
        have hlen1 : (loadSlotBytes .rax src).length = 8 := rfl
        have hd2 : decodeCallLinkAt code (st.pc + 8) = some (.storeSlot .rax (8 * dst), 8) := by
          rw [hpc, ← hlen1]; exact decode_storeSlot hb2 (by omega)
        have hstep := execCallLink_none_to_cost (linkEnv := mkLinkEnv linkTable) <|
          ExecCallLink.step (.loadSlot (linkEnv := fun _ => none) (havoc := havoc) hrun hd1 (by omega))
            (.single (.storeSlot hrun hd2 (by simp only [setSlotReg, halloc]; omega)))
        have hval : readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * src)) = env src := hf src hsrc hsrc_def
        refine ⟨2, 2, _, hstep, Nat.le_refl _, Nat.le_refl _, hmEnd,
          ⟨hrun, by simp [hpcEnd, hpc], ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_max_left _ _⟩⟩
        simp only [evalScalarCallStmt, getSlotReg, setSlotReg, hval]
        exact frameMatches_update hf hdst (by omega)
      · cases hv
    · cases hdef
  | binOp op dst lhs rhs =>
    intro defInit defInit' curStart curEnd restStart restEnd pcStart pcEnd st env hdef hm hv _ hrun hpc _ halloc _ hf _
    simp only [checkStmtDefInit] at hdef
    split at hdef
    · rename_i hlr_c
      injection hdef with hdef; subst hdef
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hlr_c
      rcases hlr_c with ⟨hlhs_def, hrhs_def⟩
      simp only [validateStmt, Bool.and_eq_true, decide_eq_true_eq] at hv
      split at hv
      · rename_i hdlr
        rcases hdlr with ⟨⟨hdst, hlhs⟩, hrhs⟩
        rcases cursorMatches_consumeAt hm hv with ⟨hb, hmEnd, hpcEnd, _⟩
        have hb_assoc : hasBytesAt code pcStart
            (loadSlotBytes .rax lhs ++ (loadSlotBytes .rcx rhs ++
              (binOpCoreBytes op ++ storeSlotBytes .rax dst))) := by
          simpa [List.append_assoc] using hb
        rcases hasBytesAt_append.mp hb_assoc with ⟨hb1, hb234⟩
        rcases hasBytesAt_append.mp hb234 with ⟨hb2, hb34⟩
        rcases hasBytesAt_append.mp hb34 with ⟨hb3, hb4⟩
        have hd1 : decodeCallLinkAt code st.pc = some (.loadSlot .rax (8 * lhs), 8) := by
          rw [hpc]; exact decode_loadSlot hb1 (by omega)
        have hlen1 : (loadSlotBytes .rax lhs).length = 8 := rfl
        have hlen2 : (loadSlotBytes .rcx rhs).length = 8 := rfl
        have hd2 : decodeCallLinkAt code (st.pc + 8) = some (.loadSlot .rcx (8 * rhs), 8) := by
          rw [hpc, ← hlen1]; exact decode_loadSlot hb2 (by omega)
        let st1 := { setSlotReg st .rax (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * lhs))) with pc := st.pc + 8 }
        have hstep1 : StepCallLink code (fun _ => none) havoc st st1 :=
          .loadSlot hrun hd1 (by omega)
        have hstep2 : StepCallLink code (fun _ => none) havoc st1 _ :=
          .loadSlot hrun hd2 (by simp only [st1, setSlotReg, halloc]; omega)
        let st2 := { setSlotReg st1 .rcx (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * rhs))) with pc := st.pc + 8 + 8 }
        have hst2_rax : st2.rax = env lhs := hf lhs hlhs hlhs_def
        have hst2_rcx : st2.rcx = env rhs := hf rhs hrhs hrhs_def
        have hb3' : hasBytesAt code st2.pc (binOpCoreBytes op) := by
          simpa [st2, hpc, hlen1, hlen2, Nat.add_assoc] using hb3
        rcases exec_binOpCore (linkEnv := fun _ => none) (havoc := havoc) (st := st2) hrun hb3' with
          ⟨sCore, st3, hexCore, hsCore_le, hrax3, hpc3, hrun3, hmem3, hsmem3, hrbx3, hrbp3,
           hr12_3, hr13_3, hr14_3, hr15_3, hrsp3, hrsp0_3, hsd3, hsa3, hsl3, hms3, hsr3, hrd3, hwr3, hret3⟩
        have hd4 : decodeCallLinkAt code st3.pc = some (.storeSlot .rax (8 * dst), 8) := by
          rw [hpc3]
          have hpc_eq : st2.pc + (binOpCoreBytes op).length =
              pcStart + (loadSlotBytes .rax lhs).length + (loadSlotBytes .rcx rhs).length + (binOpCoreBytes op).length := by
            simp [st2, hpc]
          rw [hpc_eq]
          exact decode_storeSlot hb4 (by omega)
        have hstep4 : StepCallLink code (fun _ => none) havoc st3 _ :=
          .storeSlot hrun3 hd4 (by rw [hsa3]; simp only [st2, st1, setSlotReg, halloc]; omega)
        have hexAll : ExecCallLinkCost code (mkLinkEnv linkTable) havoc (2 + (sCore + 1)) (2 + (sCore + 1)) st _ :=
          execCallLink_none_to_cost <|
            ExecCallLink.trans (ExecCallLink.step hstep1 (.single hstep2))
              (ExecCallLink.trans hexCore (.single hstep4))
        have hlenStore : (storeSlotBytes .rax dst).length = 8 := rfl
        refine ⟨2 + (sCore + 1), 2 + (sCore + 1), _, hexAll,
          by simp only [evalStmtStepBound]; omega,
          by simp only [evalStmtInclusiveStepBound]; omega, hmEnd,
          ⟨hrun3, ?_, ?_, hmem3, hrbx3, hrbp3, hr12_3, hr13_3, hr14_3, hr15_3, hrsp3, hrsp0_3,
           hsd3, hsa3, hsl3, hsr3, hrd3, hwr3, hret3, by rw [hms3]; exact Nat.le_max_left _ _⟩⟩
        · simp only [hpcEnd, hpc3, st2, hpc, List.length_append, hlen1, hlen2, hlenStore]
          omega
        · simp only [evalScalarCallStmt, getSlotReg, hrax3, hst2_rax, hst2_rcx, hrsp3, hsmem3]
          exact frameMatches_update hf hdst (by omega)
      · cases hv
    · cases hdef
  | load w dst base idx =>
    intro defInit defInit' curStart curEnd restStart restEnd pcStart pcEnd st env hdef hm hv _ hrun hpc _ halloc _ hf hsafe
    simp only [checkStmtDefInit] at hdef
    split at hdef
    · rename_i hbi_c
      injection hdef with hdef; subst hdef
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hbi_c
      rcases hbi_c with ⟨hbase_def, hidx_def⟩
      simp only [validateStmt, Bool.and_eq_true, decide_eq_true_eq] at hv
      split at hv
      · rename_i hdbi
        rcases hdbi with ⟨⟨hdst, hbase⟩, hidx⟩
        rcases cursorMatches_consumeAt hm hv with ⟨hb, hmEnd, hpcEnd, _⟩
        have hb_assoc : hasBytesAt code pcStart
            (loadSlotBytes .rdi base ++ (loadSlotBytes .rcx idx ++
              (loadCoreBytes w ++ storeSlotBytes .rax dst))) := by
          simpa [List.append_assoc] using hb
        rcases hasBytesAt_append.mp hb_assoc with ⟨hb1, hb234⟩
        rcases hasBytesAt_append.mp hb234 with ⟨hb2, hb34⟩
        rcases hasBytesAt_append.mp hb34 with ⟨hb3, hb4⟩
        have hlen1 : (loadSlotBytes .rdi base).length = 8 := rfl
        have hlen2 : (loadSlotBytes .rcx idx).length = 8 := rfl
        have hlen4 : (storeSlotBytes .rax dst).length = 8 := rfl
        have hd1 : decodeCallLinkAt code st.pc = some (.loadSlot .rdi (8 * base), 8) := by
          rw [hpc]; exact decode_loadSlot hb1 (by omega)
        have hd2 : decodeCallLinkAt code (st.pc + 8) = some (.loadSlot .rcx (8 * idx), 8) := by
          rw [hpc, ← hlen1]; exact decode_loadSlot hb2 (by omega)
        have hd3 : decodeCallLinkAt code (st.pc + 8 + 8) = some (.loadMem w, (loadCoreBytes w).length) := by
          have hpc3 : st.pc + 8 + 8 = pcStart + (loadSlotBytes .rdi base).length + (loadSlotBytes .rcx idx).length := by
            simp [hpc]
          rw [hpc3]; exact decode_loadCore hb3
        have hd4 : decodeCallLinkAt code (st.pc + 8 + 8 + (loadCoreBytes w).length) =
            some (.storeSlot .rax (8 * dst), 8) := by
          have hpc4 : st.pc + 8 + 8 + (loadCoreBytes w).length =
              pcStart + (loadSlotBytes .rdi base).length + (loadSlotBytes .rcx idx).length + (loadCoreBytes w).length := by
            simp [hpc]
          rw [hpc4]; exact decode_storeSlot hb4 (by omega)
        have hbase_eq : readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * base)) = env base := hf base hbase hbase_def
        have hidx_eq : readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * idx)) = env idx := hf idx hidx hidx_def
        have hauth : inAnyRangeSpanB (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * base)) +
            readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * idx))) w.byteWidth st.readable = true := by
          rw [hbase_eq, hidx_eq]; exact hsafe
        have hstep := execCallLink_none_to_cost (linkEnv := mkLinkEnv linkTable) <|
          ExecCallLink.step (.loadSlot (linkEnv := fun _ => none) (havoc := havoc) hrun hd1 (by omega))
            (ExecCallLink.step (.loadSlot hrun hd2 (by simp only [setSlotReg, halloc]; omega))
              (ExecCallLink.step (.loadMem hrun hd3 hauth)
                (.single (.storeSlot hrun hd4 (by simp only [setSlotReg, halloc]; omega)))))
        refine ⟨4, 4, _, hstep, Nat.le_refl _, Nat.le_refl _, hmEnd,
          ⟨hrun, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, Nat.le_max_left _ _⟩⟩
        · simp only [hpcEnd, hpc, List.length_append, hlen1, hlen2, hlen4]; omega
        · simp only [evalScalarCallStmt, getSlotReg, setSlotReg, hbase_eq, hidx_eq]
          exact frameMatches_update hf hdst (by omega)
      · cases hv
    · cases hdef
  | call dst calleeIdx calleeHash args =>
    intro defInit defInit' curStart curEnd restStart restEnd pcStart pcEnd st env hdef hm hv hpcEnd_lt hrun hpc halign halloc hstack hf hsafe
    have ⟨hargs_def, hdef_eq⟩ : (∀ s ∈ args, s ∈ defInit) ∧ defInit' = addUniqueNat dst defInit := by
      simp only [checkStmtDefInit] at hdef
      split at hdef
      · rename_i hc; injection hdef with heq
        exact ⟨fun s hs => List.contains_iff_mem.mp (List.all_eq_true.mp hc s hs), heq.symm⟩
      · cases hdef
    subst hdef_eq
    simp only [validateStmt, Bool.and_eq_true, decide_eq_true_eq] at hv
    split at hv
    · rename_i hda
      rcases hda with ⟨hdst, hargs_le⟩
      cases hget : linkTable[calleeIdx]? with
      | none => rw [hget] at hv; simp at hv
      | some e =>
        rw [hget] at hv; simp only at hv
        by_cases hhc : (e.contract.fnHash == calleeHash) = true ∧ (e.contract.arity == args.length) = true
        · simp only [hhc] at hv
          cases hma : validateCallArgs numSlots callArgRegs args curStart restStart pcStart with
          | err => rw [hma] at hv; simp at hv
          | ok cur1 rest1 pc1 =>
            rw [hma] at hv; simp only at hv
            by_cases hc1_lt : pc1 + 5 < 2 ^ 31
            · simp only [hc1_lt, ↓reduceIte] at hv
              have hnodup : callArgRegs.Nodup := by decide
              rcases exec_validateCallArgs (linkEnv := fun _ => none) (havoc := havoc)
                  hfr_bound hfr_lt callArgRegs args defInit curStart cur1 restStart rest1 pcStart pc1 st env hnodup hargs_def hm hma hrun hpc halloc hf with
                ⟨sArgs, st1, hexArgs, hsArgs_le, hm1, hpc1, hrun1, hargVals, _,
                 hmem1, hsmem1, hrbx1, hrbp1, hr12_1, hr13_1, hr14_1, hr15_1,
                 hrsp1, hrsp0_1, hsd1, hsa1, hsl1, hms1, hsr1, hrd1, hwr1, hret1⟩
              rcases cursorMatches_consumeAt hm1 hv with ⟨hbRest, hmEnd, hpcEnd, _⟩
              let dispInt : Int := (e.targetOff : Int) - ((pc1 + 5 : Nat) : Int)
              have hbRest_assoc : hasBytesAt code pc1 (([0xe8] ++ i32le dispInt) ++ storeSlotBytes .rax dst) := by
                simpa [dispInt, List.append_assoc] using hbRest
              rcases hasBytesAt_append.mp hbRest_assoc with ⟨hbCall, hbStore⟩
              have hdCall : decodeCallLinkAt code st1.pc = some (.callRel32 (BitVec.ofInt 32 dispInt), 5) := by
                rw [hpc1]; exact decode_callRel32 hbCall
              have hlenCall : ([0xe8] ++ i32le dispInt).length = 5 := rfl
              have hdStore : decodeCallLinkAt code (st1.pc + 5) = some (.storeSlot .rax (8 * dst), 8) := by
                rw [hpc1, ← hlenCall]; exact decode_storeSlot hbStore (by omega)
              have he_lt : e.targetOff < 2 ^ 31 := (linkTableWellFormed_entry hwf hget).1
              have hdisp_exact : (BitVec.ofInt 32 dispInt).toInt = dispInt :=
                bv32_ofInt_toInt_exact dispInt (by simp [dispInt]; omega) (by simp [dispInt]; omega)
              have htarget : (st1.pc + 5 : Int) + (BitVec.ofInt 32 dispInt).toInt = (e.targetOff : Int) := by
                rw [hdisp_exact, hpc1]; simp [dispInt]; omega
              have hlink : mkLinkEnv linkTable (BitVec.ofNat 64 e.targetOff) = some e.contract :=
                mkLinkEnv_getElem hwf hget
              rcases hsafe with ⟨e', hget', hpre_eval⟩
              rw [hget] at hget'
              injection hget' with heq_e
              subst heq_e
              simp only [beq_iff_eq] at hhc
              have harity : e.contract.arity = args.length := hhc.2
              have harg_eq : ∀ i, i < e.contract.arity →
                  (match i with | 0 => st1.rdi | 1 => st1.rsi | 2 => st1.rdx | _ => st1.rcx) =
                  evalArgAt env args i := by
                intro i hi
                have hi_len : i < args.length := by omega
                have hs_some : ∃ s, args[i]? = some s := by
                  exact ⟨args[i]'hi_len, List.getElem?_eq_getElem hi_len⟩
                rcases hs_some with ⟨s, hs⟩
                simp only [evalArgAt, hs]
                match i with
                | 0 => exact hargVals 0 .rdi s rfl hs
                | 1 => exact hargVals 1 .rsi s rfl hs
                | 2 => exact hargVals 2 .rdx s rfl hs
                | 3 => exact hargVals 3 .rcx s rfl hs
                | k + 4 => omega
              have h_ar := e.contract.arity_ok
                st1.rdi st1.rsi st1.rdx st1.rcx
                (evalArgAt env args 0) (evalArgAt env args 1)
                (evalArgAt env args 2) (evalArgAt env args 3)
                st1.mem st1.readable st1.writable
                (fun h => harg_eq 0 h) (fun h => harg_eq 1 h)
                (fun h => harg_eq 2 h) (fun h => harg_eq 3 h)
              have h_sb_ar := e.contract.calleeStepBound_arity_ok
                st1.rdi st1.rsi st1.rdx st1.rcx
                (evalArgAt env args 0) (evalArgAt env args 1)
                (evalArgAt env args 2) (evalArgAt env args 3)
                st1.mem
                (fun h => harg_eq 0 h) (fun h => harg_eq 1 h)
                (fun h => harg_eq 2 h) (fun h => harg_eq 3 h)
              have hpre1 : e.contract.precond st1.rdi st1.rsi st1.rdx st1.rcx
                  st1.mem st1.readable st1.writable := by
                rw [h_ar.1, hmem1, hrd1, hwr1]
                exact hpre_eval
              have halign1 : st1.rsp.toNat % 16 = 0 := by rw [hrsp1]; exact halign
              have hlim1 : st1.stackDepth + 8 + e.contract.calleeStackBytes ≤ st1.stackLimit := by
                rw [hsd1, hsl1]
                simp only [maxCalleeCallStack, hget] at hstack
                omega
              let st2 : CallLinkState :=
                { st1 with
                  rax := e.contract.specRet st1.rdi st1.rsi st1.rdx st1.rcx st1.mem,
                  mem := e.contract.specMem st1.rdi st1.rsi st1.rdx st1.rcx st1.mem,
                  rcx := (havoc st1.callCount).rcx, rdx := (havoc st1.callCount).rdx,
                  rsi := (havoc st1.callCount).rsi, rdi := (havoc st1.callCount).rdi,
                  r8 := (havoc st1.callCount).r8, r9 := (havoc st1.callCount).r9,
                  r10 := (havoc st1.callCount).r10, r11 := (havoc st1.callCount).r11,
                  flags := (havoc st1.callCount).flags,
                  maxStackUsed := Nat.max st1.maxStackUsed (st1.stackDepth + 8 + e.contract.calleeStackBytes),
                  pc := st1.pc + 5,
                  callCount := st1.callCount + 1 }
              have hstepCall : StepCallLink code (mkLinkEnv linkTable) havoc st1 st2 :=
                .callRel32 hrun1 hdCall htarget hlink halign1 hlim1 hpre1
              have hcostCall : stepCallCost code (mkLinkEnv linkTable) st1 =
                  1 + e.contract.calleeStepBound (evalArgAt env args 0) (evalArgAt env args 1)
                    (evalArgAt env args 2) (evalArgAt env args 3) st.mem := by
                have hnonneg : ¬ ((e.targetOff : Int) < 0) := Int.not_lt.mpr (Int.natCast_nonneg e.targetOff)
                simp only [stepCallCost, hdCall, htarget, hnonneg, ↓reduceIte, Int.toNat_natCast, hlink]
                rw [h_sb_ar, hmem1]
              have hstepStore : StepCallLink code (fun _ => none) havoc st2 _ :=
                .storeSlot hrun1 hdStore (by simp only [st2, hsa1]; omega)
              have hexArgsC := execCallLink_none_to_cost (linkEnv := mkLinkEnv linkTable) hexArgs
              have hexStoreC := execCallLink_none_to_cost (linkEnv := mkLinkEnv linkTable) (.single hstepStore)
              have hexCallAndStore : ExecCallLinkCost code (mkLinkEnv linkTable) havoc 2
                  (stepCallCost code (mkLinkEnv linkTable) st1 + 1) st1 _ :=
                .step hstepCall hexStoreC
              have hexAll := ExecCallLinkCost.trans hexArgsC hexCallAndStore
              have hpcEnd' : pcEnd = pc1 + 13 := by
                have hlen : ([0xe8] ++ i32le ((e.targetOff : Int) - ((pc1 + 5 : Nat) : Int)) ++
                  storeSlotBytes .rax dst).length = 13 := rfl
                simpa [hlen] using hpcEnd
              refine ⟨sArgs + 2, sArgs + (stepCallCost code (mkLinkEnv linkTable) st1 + 1), _, hexAll,
                by simp only [evalStmtStepBound]; omega,
                by simp only [evalStmtInclusiveStepBound, hget, hcostCall]; omega, hmEnd,
                ⟨hrun1, ?_, ?_, ?_, hrbx1, hrbp1, hr12_1, hr13_1, hr14_1, hr15_1,
                 hrsp1, hrsp0_1, hsd1, hsa1, hsl1, hsr1, hrd1, hwr1, hret1, ?_⟩⟩
              · simp only [st2, hpcEnd', hpc1]
              · simp only [st2, evalScalarCallStmt, hget, getSlotReg, hrsp1, hsmem1]
                rw [h_ar.2.1, hmem1]
                exact frameMatches_update hf hdst (by omega)
              · simp only [st2, evalScalarCallStmt, hget]
                rw [h_ar.2.2, hmem1]
              · simp only [st2, maxCalleeCallStack, hget, hms1, hsd1, Nat.add_assoc]
                exact Nat.le_refl _
            · simp only [hc1_lt, ↓reduceIte] at hv; cases hv
        · simp only [hhc, ↓reduceIte] at hv; cases hv
    · cases hv
  | ifNz cond thenBody elseBody iht ihe =>
    intro defInit defInit' curStart curEnd restStart restEnd pcStart pcEnd st env hdef hm hv hpcEnd_lt hrun hpc halign halloc hstack hf hsafe
    have ⟨hcond_def, dT, dE, hdefT, hdefE, hdef_eq⟩ :
        cond ∈ defInit ∧ ∃ dT dE,
          checkStmtDefInit defInit thenBody = some dT ∧
          checkStmtDefInit defInit elseBody = some dE ∧
          defInit' = listInterNat dT dE := by
      simp only [checkStmtDefInit] at hdef
      split at hdef
      · cases hdef
      · rename_i hnc
        have hc : cond ∈ defInit := List.contains_iff_mem.mp (by revert hnc; cases defInit.contains cond <;> simp)
        cases ht : checkStmtDefInit defInit thenBody with
        | none => rw [ht] at hdef; cases hdef
        | some dT =>
          cases he : checkStmtDefInit defInit elseBody with
          | none => rw [ht, he] at hdef; cases hdef
          | some dE => rw [ht, he] at hdef; injection hdef with heq; exact ⟨hc, dT, dE, rfl, rfl, heq.symm⟩
    subst hdef_eq
    simp only [validateStmt, Bool.and_eq_true, decide_eq_true_eq] at hv
    split at hv
    · rename_i hcond
      split at hv
      · rename_i hlens
        rcases hlens with ⟨htlen_lt, helen_lt⟩
        cases h1 : consumeBytesAt _ curStart restStart pcStart with
        | err => rw [h1] at hv; simp at hv
        | ok cur1 rest1 pc1 =>
          rw [h1] at hv; dsimp only at hv
          cases h2 : validateStmt numSlots linkTable thenBody cur1 rest1 pc1 with
          | err => rw [h2] at hv; simp at hv
          | ok cur2 rest2 pc2 =>
            rw [h2] at hv; dsimp only at hv
            split at hv
            · rename_i hc2_eq
              simp only [beq_iff_eq] at hc2_eq
              cases h3 : consumeBytesAt _ cur2 rest2 pc2 with
              | err => rw [h3] at hv; simp at hv
              | ok cur3 rest3 pc3 =>
                rw [h3] at hv; dsimp only at hv
                cases h4 : validateStmt numSlots linkTable elseBody cur3 rest3 pc3 with
                | err => rw [h4] at hv; simp at hv
                | ok cur4 rest4 pc4 =>
                  rw [h4] at hv; dsimp only at hv
                  split at hv
                  · rename_i hc4_eq
                    simp only [beq_iff_eq] at hc4_eq
                    simp only [ScanResPc.ok.injEq] at hv
                    rcases hv with ⟨rfl, rfl, rfl⟩
                    rcases cursorMatches_consumeAt hm h1 with ⟨hbHdr, hm1, hpc1, _⟩
                    have hm2 : CursorMatches code cur2 rest2 pc2 := validateStmt_cursor_mono thenBody cur1 cur2 rest1 rest2 pc1 pc2 hm1 h2
                    rcases cursorMatches_consumeAt hm2 h3 with ⟨hbJmp, hm3, hpc3, _⟩
                    have hm4 : CursorMatches code cur4 rest4 pc4 := validateStmt_cursor_mono elseBody cur3 cur4 rest3 rest4 pc3 pc4 hm3 h4
                    have hbHdr' : hasBytesAt code pcStart
                        (loadSlotBytes .rax cond ++ ([0x48, 0x85, 0xc0] ++ ([0x0f, 0x84] ++ i32le (stmtByteLen thenBody + 5 : Nat)))) := by
                      simpa [List.append_assoc] using hbHdr
                    rcases hasBytesAt_append.mp hbHdr' with ⟨hbLd, hbTestJe⟩
                    rcases hasBytesAt_append.mp hbTestJe with ⟨hbTest, hbJe⟩
                    have hdLd : decodeCallLinkAt code st.pc = some (.loadSlot .rax (8 * cond), 8) := by
                      rw [hpc]; exact decode_loadSlot hbLd (by omega)
                    have hlenLd : (loadSlotBytes .rax cond).length = 8 := rfl
                    have hdTest : decodeCallLinkAt code (st.pc + 8) = some (.testRaxRax, 3) := by
                      unfold decodeCallLinkAt; rw [hpc, ← hlenLd, hbTest]; rfl
                    have hdJe : decodeCallLinkAt code (st.pc + 8 + 3) =
                        some (.jeRel32 (BitVec.ofInt 32 (stmtByteLen thenBody + 5 : Nat)), 6) := by
                      rw [hpc, ← hlenLd]; exact decode_jeRel32 hbJe
                    have hlenHdr : (loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++
                        i32le (stmtByteLen thenBody + 5 : Nat)).length = 17 := rfl
                    have hlenJmp : ([0xe9] ++ i32le (stmtByteLen elseBody : Nat)).length = 5 := rfl
                    have hcond_val : readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * cond)) = env cond :=
                      hf cond hcond hcond_def
                    let stL : CallLinkState :=
                      { setSlotReg st .rax (readU64 st.stackMem (st.rsp + BitVec.ofNat 64 (8 * cond))) with pc := st.pc + 8 }
                    let stT : CallLinkState :=
                      { stL with flags := { zf := stL.rax == 0#64, sf := stL.rax.msb, of := false, cf := false },
                                 pc := st.pc + 8 + 3 }
                    have hstepLd : StepCallLink code (fun _ => none) havoc st stL :=
                      .loadSlot hrun hdLd (by omega)
                    have hstepTest : StepCallLink code (fun _ => none) havoc stL stT :=
                      .testRaxRax hrun hdTest
                    by_cases hnz : (env cond != 0#64) = true
                    · -- THEN branch taken (zf = false)
                      have hzf : (env cond == 0#64) = false := by
                        simp only [bne, Bool.not_eq_true'] at hnz; exact hnz
                      let stJ : CallLinkState := { stT with pc := pc1 }
                      have hstepJe : StepCallLink code (fun _ => none) havoc stT stJ :=
                        .jeRel32 hrun hdJe (nextPc := pc1) (by
                          simp only [stT, stL, setSlotReg, hcond_val, hzf, Bool.false_eq_true, ↓reduceIte,
                            hpc1, hpc, hlenHdr])
                      have hexPre : ExecCallLinkCost code (mkLinkEnv linkTable) havoc 3 3 st stJ :=
                        execCallLink_none_to_cost <|
                          ExecCallLink.step hstepLd (ExecCallLink.step hstepTest (.single hstepJe))
                      have hst_lim_t : stJ.stackDepth + maxCalleeCallStack linkTable thenBody ≤ stJ.stackLimit :=
                        Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hstack
                      have hsafe_t : StmtSafe linkTable stJ.readable stJ.writable thenBody env stJ.mem := by
                        simpa [StmtSafe, hnz, stJ, stT, stL] using hsafe
                      have hc2_lt : pc2 < 2 ^ 31 := by omega
                      rcases iht defInit dT cur1 cur2 rest1 rest2 pc1 pc2 stJ env hdefT hm1 h2 hc2_lt hrun rfl halign halloc hst_lim_t hf hsafe_t with
                        ⟨sThen, tThen, st2, hexThen, hsThen_le, htThen_le, _, hinv2⟩
                      have hdJmp : decodeCallLinkAt code st2.pc =
                          some (.jmpRel32 (BitVec.ofInt 32 (stmtByteLen elseBody : Nat)), 5) := by
                        rw [hinv2.pc_eq]; exact decode_jmpRel32 hbJmp
                      have hdisp_e : (BitVec.ofInt 32 (stmtByteLen elseBody : Nat)).toInt =
                          (stmtByteLen elseBody : Int) :=
                        bv32_ofInt_toInt_exact _ (by omega) (by omega)
                      have hstepJmp : StepCallLink code (fun _ => none) havoc st2 { st2 with pc := pc4 } :=
                        .jmpRel32 hinv2.halted_false hdJmp (nextPc := pc4) (by
                          rw [hdisp_e, hinv2.pc_eq, hc4_eq, hpc3, hlenJmp]; omega)
                      have hexJmp := execCallLink_none_to_cost (linkEnv := mkLinkEnv linkTable) (.single hstepJmp)
                      refine ⟨3 + (sThen + 1), 3 + (tThen + 1), _,
                        ExecCallLinkCost.trans hexPre (ExecCallLinkCost.trans hexThen hexJmp),
                        by simp only [evalStmtStepBound, hnz, ↓reduceIte]; exact Nat.add_le_add_left (Nat.add_le_add_right hsThen_le 1) 3,
                        by simp only [evalStmtInclusiveStepBound, hnz, ↓reduceIte]; exact Nat.add_le_add_left (Nat.add_le_add_right htThen_le 1) 3,
                        hm4, ⟨hinv2.halted_false, rfl, ?_, ?_,
                         hinv2.rbx_eq, hinv2.rbp_eq, hinv2.r12_eq, hinv2.r13_eq, hinv2.r14_eq, hinv2.r15_eq,
                         hinv2.rsp_eq, hinv2.rsp0_eq, hinv2.depth_eq, hinv2.alloc_eq, hinv2.limit_eq,
                         hinv2.saved_eq, hinv2.readable_eq, hinv2.writable_eq, hinv2.retPc_eq, ?_⟩⟩
                      · simpa [evalScalarCallStmt, hnz, stJ, stT, stL] using
                          frameMatches_mono (fun x hx => (mem_listInterNat.mp hx).1) hinv2.frame
                      · simpa [evalScalarCallStmt, hnz, stJ, stT, stL] using hinv2.mem_eq
                      · exact Nat.le_trans hinv2.maxStack_le
                          (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                            Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) (Nat.le_max_right _ _)⟩)
                    · -- ELSE branch taken (zf = true)
                      have hzf : (env cond == 0#64) = true := by
                        cases hb : (env cond == 0#64)
                        · exfalso; apply hnz; simp [bne, hb]
                        · rfl
                      have hdisp_t : (BitVec.ofInt 32 (stmtByteLen thenBody + 5 : Nat)).toInt =
                          ((stmtByteLen thenBody + 5 : Nat) : Int) :=
                        bv32_ofInt_toInt_exact _ (by omega) (by omega)
                      let stJ : CallLinkState := { stT with pc := pc3 }
                      have hstepJe : StepCallLink code (fun _ => none) havoc stT stJ :=
                        .jeRel32 hrun hdJe (nextPc := pc3) (by
                          simp only [stT, stL, setSlotReg, hcond_val, hzf, ↓reduceIte, hdisp_t,
                            hpc3, hc2_eq, hpc1, hpc, hlenHdr, hlenJmp]
                          omega)
                      have hexPre : ExecCallLinkCost code (mkLinkEnv linkTable) havoc 3 3 st stJ :=
                        execCallLink_none_to_cost <|
                          ExecCallLink.step hstepLd (ExecCallLink.step hstepTest (.single hstepJe))
                      have hst_lim_e : stJ.stackDepth + maxCalleeCallStack linkTable elseBody ≤ stJ.stackLimit :=
                        Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hstack
                      have hnz_f : (env cond != 0#64) = false := by
                        cases hb : (env cond != 0#64) <;> simp_all
                      have hsafe_e : StmtSafe linkTable stJ.readable stJ.writable elseBody env stJ.mem := by
                        simpa [StmtSafe, hnz_f, stJ, stT, stL] using hsafe
                      rcases ihe defInit dE cur3 cur4 rest3 rest4 pc3 pc4 stJ env hdefE hm3 h4 hpcEnd_lt hrun rfl halign halloc hst_lim_e hf hsafe_e with
                        ⟨sElse, tElse, st4, hexElse, hsElse_le, htElse_le, _, hinv4⟩
                      refine ⟨3 + sElse, 3 + tElse, st4, ExecCallLinkCost.trans hexPre hexElse,
                        by simp only [evalStmtStepBound, hnz_f, Bool.false_eq_true, ↓reduceIte]; exact Nat.add_le_add_left hsElse_le 3,
                        by simp only [evalStmtInclusiveStepBound, hnz_f, Bool.false_eq_true, ↓reduceIte]; exact Nat.add_le_add_left htElse_le 3,
                        hm4,
                        ⟨hinv4.halted_false, hinv4.pc_eq, ?_, ?_,
                         hinv4.rbx_eq, hinv4.rbp_eq, hinv4.r12_eq, hinv4.r13_eq, hinv4.r14_eq, hinv4.r15_eq,
                         hinv4.rsp_eq, hinv4.rsp0_eq, hinv4.depth_eq, hinv4.alloc_eq, hinv4.limit_eq,
                         hinv4.saved_eq, hinv4.readable_eq, hinv4.writable_eq, hinv4.retPc_eq, ?_⟩⟩
                      · simpa [evalScalarCallStmt, hnz_f, stJ, stT, stL] using
                          frameMatches_mono (fun x hx => (mem_listInterNat.mp hx).2) hinv4.frame
                      · simpa [evalScalarCallStmt, hnz_f, stJ, stT, stL] using hinv4.mem_eq
                      · exact Nat.le_trans hinv4.maxStack_le
                          (Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                            Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) (Nat.le_max_right _ _)⟩)
                  · cases hv
            · cases hv
      · cases hv
    · cases hv
  | forLoop countSlot iterSlot body ihb =>
    intro defInit defInit' curStart curEnd restStart restEnd pcStart pcEnd st env hdef hm hv hpcEnd_lt hrun hpc halign halloc hstack hf hsafe
    have ⟨hcnt_def, dBody, hdefBody, hdef_eq⟩ :
        countSlot ∈ defInit ∧ ∃ dBody,
          checkStmtDefInit (addUniqueNat iterSlot defInit) body = some dBody ∧
          defInit' = defInit := by
      simp only [checkStmtDefInit] at hdef
      split at hdef
      · cases hdef
      · rename_i hnc
        have hc : countSlot ∈ defInit := List.contains_iff_mem.mp (by revert hnc; cases defInit.contains countSlot <;> simp)
        cases hb : checkStmtDefInit (addUniqueNat iterSlot defInit) body with
        | none => rw [hb] at hdef; cases hdef
        | some dB => rw [hb] at hdef; injection hdef with heq; exact ⟨hc, dB, rfl, heq.symm⟩
    cases hdef_eq
    have hiter_in : iterSlot ∈ addUniqueNat iterSlot defInit := mem_addUniqueNat.mpr (Or.inl rfl)
    have hcnt_in : countSlot ∈ addUniqueNat iterSlot defInit := mem_addUniqueNat.mpr (Or.inr hcnt_def)
    simp only [validateStmt, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hv
    split at hv
    · rename_i hconds
      rcases hconds with ⟨⟨⟨⟨hcnt_lt, hiter_lt⟩, hci_ne⟩, hnw_cnt⟩, hnw_iter⟩
      split at hv
      · rename_i hblen_lt
        cases h1 : consumeBytesAt _ curStart restStart pcStart with
        | err => rw [h1] at hv; simp at hv
        | ok cur1 rest1 pc1 =>
          rw [h1] at hv; dsimp only at hv
          cases h2 : validateStmt numSlots linkTable body cur1 rest1 pc1 with
          | err => rw [h2] at hv; simp at hv
          | ok cur2 rest2 pc2 =>
            rw [h2] at hv; dsimp only at hv
            split at hv
            · rename_i hc2_eq
              simp only [beq_iff_eq] at hc2_eq
              rcases cursorMatches_consumeAt hm h1 with ⟨hbHdr, hm1, hpc1, _⟩
              have hm2 : CursorMatches code cur2 rest2 pc2 := validateStmt_cursor_mono body cur1 cur2 rest1 rest2 pc1 pc2 hm1 h2
              rcases cursorMatches_consumeAt hm2 hv with ⟨hbLatch, hmEnd, hpcEnd, _⟩
              -- Split header bytes: xorEaxEax (2) + storeIter (8) + [headPc]: loadIter (8) + loadCnt (8) + cmp (3) + jae (6)
              have hbHdr' : hasBytesAt code pcStart
                  ([0x31, 0xc0] ++ (storeSlotBytes .rax iterSlot ++
                    (loadSlotBytes .rax iterSlot ++ (loadSlotBytes .rcx countSlot ++
                      ([0x48, 0x39, 0xc8] ++ ([0x0f, 0x83] ++ i32le (stmtByteLen body + 24 : Nat))))))) := by
                simpa [List.append_assoc] using hbHdr
              rcases hasBytesAt_append.mp hbHdr' with ⟨hbXor, hbR1⟩
              rcases hasBytesAt_append.mp hbR1 with ⟨hbSt0, hbR2⟩
              rcases hasBytesAt_append.mp hbR2 with ⟨hbLdI, hbR3⟩
              rcases hasBytesAt_append.mp hbR3 with ⟨hbLdC, hbR4⟩
              rcases hasBytesAt_append.mp hbR4 with ⟨hbCmp, hbJae⟩
              -- Split latch bytes: loadIter (8) + incRax (3) + storeIter (8) + jmp (5)
              have hbLatch' : hasBytesAt code pc2
                  (loadSlotBytes .rax iterSlot ++ ([0x48, 0xff, 0xc0] ++
                    (storeSlotBytes .rax iterSlot ++ ([0xe9] ++ i32le (-((stmtByteLen body + 49 : Nat) : Int)))))) := by
                simpa [List.append_assoc] using hbLatch
              rcases hasBytesAt_append.mp hbLatch' with ⟨hbLLd, hbL1⟩
              rcases hasBytesAt_append.mp hbL1 with ⟨hbLInc, hbL2⟩
              rcases hasBytesAt_append.mp hbL2 with ⟨hbLSt, hbLJmp⟩
              let headPc := pcStart + 10
              have hlenStI : (storeSlotBytes .rax iterSlot).length = 8 := rfl
              have hlenLdI : (loadSlotBytes .rax iterSlot).length = 8 := rfl
              have hlenLdC : (loadSlotBytes .rcx countSlot).length = 8 := rfl
              have hlenHdr : ([0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
                  loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
                  [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (stmtByteLen body + 24 : Nat)).length = 35 := rfl
              have hlenLatch : (loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
                  storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le (-((stmtByteLen body + 49 : Nat) : Int))).length = 24 := rfl
              have hlenXor : ([0x31, 0xc0] : List UInt8).length = 2 := rfl
              have hlenCmp : ([0x48, 0x39, 0xc8] : List UInt8).length = 3 := rfl
              have hlenInc : ([0x48, 0xff, 0xc0] : List UInt8).length = 3 := rfl
              have hdXor : decodeCallLinkAt code st.pc = some (.xorEaxEax, 2) := by
                unfold decodeCallLinkAt; rw [hpc, hbXor]; rfl
              have hdSt0 : decodeCallLinkAt code (st.pc + 2) = some (.storeSlot .rax (8 * iterSlot), 8) := by
                rw [hpc, ← hlenXor]; exact decode_storeSlot hbSt0 (by omega)
              have hdLdI : decodeCallLinkAt code headPc = some (.loadSlot .rax (8 * iterSlot), 8) := by
                have : pcStart + ([0x31, 0xc0] : List UInt8).length + (storeSlotBytes .rax iterSlot).length = headPc := by
                  simp [headPc, hlenXor]
                rw [← this]; exact decode_loadSlot hbLdI (by omega)
              have hdLdC : decodeCallLinkAt code (headPc + 8) = some (.loadSlot .rcx (8 * countSlot), 8) := by
                have : pcStart + ([0x31, 0xc0] : List UInt8).length + (storeSlotBytes .rax iterSlot).length +
                    (loadSlotBytes .rax iterSlot).length = headPc + 8 := by
                  simp [headPc, hlenXor]
                rw [← this]; exact decode_loadSlot hbLdC (by omega)
              have hdCmp : decodeCallLinkAt code (headPc + 16) = some (.cmpRaxRcx, 3) := by
                have : pcStart + ([0x31, 0xc0] : List UInt8).length + (storeSlotBytes .rax iterSlot).length +
                    (loadSlotBytes .rax iterSlot).length + (loadSlotBytes .rcx countSlot).length = headPc + 16 := by
                  simp [headPc, hlenXor]
                unfold decodeCallLinkAt; rw [← this, hbCmp]; rfl
              have hdJae : decodeCallLinkAt code (headPc + 19) =
                  some (.jaeRel32 (BitVec.ofInt 32 (stmtByteLen body + 24 : Nat)), 6) := by
                have : pcStart + ([0x31, 0xc0] : List UInt8).length + (storeSlotBytes .rax iterSlot).length +
                    (loadSlotBytes .rax iterSlot).length + (loadSlotBytes .rcx countSlot).length +
                    ([0x48, 0x39, 0xc8] : List UInt8).length = headPc + 19 := by
                  simp [headPc, hlenXor, hlenCmp]
                rw [← this]; exact decode_jaeRel32 hbJae
              have hdLLd : decodeCallLinkAt code pc2 = some (.loadSlot .rax (8 * iterSlot), 8) :=
                decode_loadSlot hbLLd (by omega)
              have hdLInc : decodeCallLinkAt code (pc2 + 8) = some (.incRax, 3) := by
                unfold decodeCallLinkAt; rw [← hlenLdI, hbLInc]; rfl
              have hdLSt : decodeCallLinkAt code (pc2 + 11) = some (.storeSlot .rax (8 * iterSlot), 8) := by
                have : pc2 + (loadSlotBytes .rax iterSlot).length + ([0x48, 0xff, 0xc0] : List UInt8).length = pc2 + 11 := by
                  simp [hlenInc]
                rw [← this]; exact decode_storeSlot hbLSt (by omega)
              have hdLJmp : decodeCallLinkAt code (pc2 + 19) =
                  some (.jmpRel32 (BitVec.ofInt 32 (-((stmtByteLen body + 49 : Nat) : Int))), 5) := by
                have : pc2 + (loadSlotBytes .rax iterSlot).length + ([0x48, 0xff, 0xc0] : List UInt8).length +
                    (storeSlotBytes .rax iterSlot).length = pc2 + 19 := by
                  simp [hlenInc]
                rw [← this]; exact decode_jmpRel32 hbLJmp
              -- Execute init: xor eax, eax; storeSlot iterSlot
              let stInit1 : CallLinkState := { st with rax := 0#64, pc := st.pc + 2 }
              let st0 : CallLinkState :=
                { stInit1 with
                  stackMem := writeU64 stInit1.stackMem (stInit1.rsp + BitVec.ofNat 64 (8 * iterSlot)) (getSlotReg stInit1 .rax),
                  pc := stInit1.pc + 8 }
              have hstepInit : ExecCallLinkCost code (mkLinkEnv linkTable) havoc 2 2 st st0 :=
                execCallLink_none_to_cost <|
                  ExecCallLink.step (.xorEaxEax hrun hdXor)
                    (.single (.storeSlot (st := stInit1) hrun hdSt0 (by simp only [stInit1, halloc]; omega)))
              have hst0_pc : st0.pc = headPc := by simp [st0, stInit1, headPc, hpc]
              let env0 := updateSlot env iterSlot 0#64
              have hfm0 : FrameMatches numSlots (addUniqueNat iterSlot defInit) st0.rsp st0.stackMem env0 :=
                frameMatches_update hf hiter_lt (by omega)
              rcases hsafe with ⟨hcnt_bound, hiterSafe⟩
              let cnt := (env countSlot).toNat
              let stepEval := fun (i : BitVec 64) (e : SlotEnv) (m : Mem) =>
                let (e1, m1) := evalScalarCallStmt linkTable body e m
                (updateSlot e1 iterSlot (i + 1#64), m1)
              let stepSafe := fun (_ : BitVec 64) (e : SlotEnv) (m : Mem) =>
                StmtSafe linkTable st.readable st.writable body e m
              -- Loop induction over remaining iterations `rem` starting at `base` with `base + rem = cnt`
              have hloop :
                  ∀ (rem base : Nat) (curSt : CallLinkState) (curEnv : SlotEnv),
                    base + rem = cnt →
                    curSt.halted = false →
                    curSt.pc = headPc →
                    curSt.rsp.toNat % 16 = 0 →
                    curSt.stackAlloc = frameBytes →
                    curSt.stackDepth + maxCalleeCallStack linkTable body ≤ curSt.stackLimit →
                    curSt.readable = st.readable →
                    curSt.writable = st.writable →
                    FrameMatches numSlots (addUniqueNat iterSlot defInit) curSt.rsp curSt.stackMem curEnv →
                    curEnv iterSlot = BitVec.ofNat 64 base →
                    curEnv countSlot = BitVec.ofNat 64 cnt →
                    ForIterSafe stepEval stepSafe base rem curEnv curSt.mem →
                    let res := evalForIter stepEval base rem curEnv curSt.mem
                    ∃ steps totalSteps finSt,
                      ExecCallLinkCost code (mkLinkEnv linkTable) havoc steps totalSteps curSt finSt ∧
                      steps ≤ evalForStepBound linkTable iterSlot body (evalStmtStepBound linkTable body) base rem curEnv curSt.mem ∧
                      totalSteps ≤ evalForInclusiveStepBound linkTable iterSlot body (evalStmtInclusiveStepBound linkTable body) base rem curEnv curSt.mem ∧
                      StmtPostInv numSlots (addUniqueNat iterSlot defInit) curSt finSt pcEnd res.1 res.2 (maxCalleeCallStack linkTable body) := by
                intro rem
                induction rem with
                | zero =>
                  intro base curSt curEnv hsum hrunC hpcC _ hallocC _ _ _ hfC hiterC hcntC _
                  have hbe : base = cnt := by omega
                  subst hbe
                  have hldI_val : readU64 curSt.stackMem (curSt.rsp + BitVec.ofNat 64 (8 * iterSlot)) =
                      BitVec.ofNat 64 cnt := (hfC iterSlot hiter_lt hiter_in).trans hiterC
                  have hldC_val : readU64 curSt.stackMem (curSt.rsp + BitVec.ofNat 64 (8 * countSlot)) =
                      BitVec.ofNat 64 cnt := (hfC countSlot hcnt_lt hcnt_in).trans hcntC
                  let stH1 : CallLinkState :=
                    { setSlotReg curSt .rax (readU64 curSt.stackMem (curSt.rsp + BitVec.ofNat 64 (8 * iterSlot))) with
                      pc := curSt.pc + 8 }
                  let stH2 : CallLinkState :=
                    { setSlotReg stH1 .rcx (readU64 stH1.stackMem (stH1.rsp + BitVec.ofNat 64 (8 * countSlot))) with
                      pc := stH1.pc + 8 }
                  let stH3 : CallLinkState :=
                    { stH2 with flags := cmpFlags64 stH2.rax stH2.rcx, pc := stH2.pc + 3 }
                  let stH4 : CallLinkState := { stH3 with pc := pcEnd }
                  have hs1 : StepCallLink code (fun _ => none) havoc curSt stH1 :=
                    .loadSlot hrunC (by rw [hpcC]; exact hdLdI) (by omega)
                  have hs2 : StepCallLink code (fun _ => none) havoc stH1 stH2 :=
                    .loadSlot hrunC (by simp only [stH1, hpcC]; exact hdLdC) (by simp only [stH1, setSlotReg, hallocC]; omega)
                  have hs3 : StepCallLink code (fun _ => none) havoc stH2 stH3 :=
                    .cmpRaxRcx hrunC (by simp only [stH2, stH1, hpcC]; exact hdCmp)
                  have hdisp_exit : (BitVec.ofInt 32 (stmtByteLen body + 24 : Nat)).toInt =
                      ((stmtByteLen body + 24 : Nat) : Int) :=
                    bv32_ofInt_toInt_exact _ (by omega) (by omega)
                  have hcf_f : BitVec.ult (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 cnt) = false := by
                    simp [BitVec.ult]
                  have hs4 : StepCallLink code (fun _ => none) havoc stH3 stH4 :=
                    .jaeRel32 hrunC (by simp only [stH3, stH2, stH1, hpcC]; exact hdJae) (nextPc := pcEnd) (by
                      simp only [stH3, stH2, stH1, setSlotReg, cmpFlags64, hldI_val, hldC_val, hcf_f,
                        Bool.not_false, ↓reduceIte, hdisp_exit, hpcEnd, hc2_eq, hpc1, hpcC,
                        headPc, hlenHdr, hlenLatch]
                      omega)
                  have hexExit : ExecCallLinkCost code (mkLinkEnv linkTable) havoc 4 4 curSt stH4 :=
                    execCallLink_none_to_cost <|
                      ExecCallLink.step hs1 (ExecCallLink.step hs2 (ExecCallLink.step hs3 (.single hs4)))
                  exact ⟨4, 4, stH4, hexExit, Nat.le_refl _, Nat.le_refl _,
                    ⟨hrunC, rfl, hfC, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                     rfl, rfl, rfl, rfl, Nat.le_max_left _ _⟩⟩
                | succ k ihk =>
                  intro base curSt curEnv hsum hrunC hpcC halignC hallocC hlimC hrdC hwrC hfC hiterC hcntC hsafeC
                  rcases hsafeC with ⟨hbodySafe, hremSafe⟩
                  have hldI_val : readU64 curSt.stackMem (curSt.rsp + BitVec.ofNat 64 (8 * iterSlot)) =
                      BitVec.ofNat 64 base := by rw [hfC iterSlot hiter_lt hiter_in, hiterC]
                  have hldC_val : readU64 curSt.stackMem (curSt.rsp + BitVec.ofNat 64 (8 * countSlot)) =
                      BitVec.ofNat 64 cnt := by rw [hfC countSlot hcnt_lt hcnt_in, hcntC]
                  let stH1 : CallLinkState :=
                    { setSlotReg curSt .rax (readU64 curSt.stackMem (curSt.rsp + BitVec.ofNat 64 (8 * iterSlot))) with
                      pc := curSt.pc + 8 }
                  let stH2 : CallLinkState :=
                    { setSlotReg stH1 .rcx (readU64 stH1.stackMem (stH1.rsp + BitVec.ofNat 64 (8 * countSlot))) with
                      pc := stH1.pc + 8 }
                  let stH3 : CallLinkState :=
                    { stH2 with flags := cmpFlags64 stH2.rax stH2.rcx, pc := stH2.pc + 3 }
                  let stH4 : CallLinkState := { stH3 with pc := pc1 }
                  have hs1 : StepCallLink code (fun _ => none) havoc curSt stH1 :=
                    .loadSlot hrunC (by rw [hpcC]; exact hdLdI) (by omega)
                  have hs2 : StepCallLink code (fun _ => none) havoc stH1 stH2 :=
                    .loadSlot hrunC (by simp only [stH1, hpcC]; exact hdLdC) (by simp only [stH1, setSlotReg, hallocC]; omega)
                  have hs3 : StepCallLink code (fun _ => none) havoc stH2 stH3 :=
                    .cmpRaxRcx hrunC (by simp only [stH2, stH1, hpcC]; exact hdCmp)
                  have hcf_t : BitVec.ult (BitVec.ofNat 64 base) (BitVec.ofNat 64 cnt) = true := by
                    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                    omega
                  have hs4 : StepCallLink code (fun _ => none) havoc stH3 stH4 :=
                    .jaeRel32 hrunC (by simp only [stH3, stH2, stH1, hpcC]; exact hdJae) (nextPc := pc1) (by
                      simp only [stH3, stH2, stH1, setSlotReg, cmpFlags64, hldI_val, hldC_val, hcf_t,
                        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpc1, hpcC, headPc, hlenHdr])
                  have hexHead : ExecCallLinkCost code (mkLinkEnv linkTable) havoc 4 4 curSt stH4 :=
                    execCallLink_none_to_cost <|
                      ExecCallLink.step hs1 (ExecCallLink.step hs2 (ExecCallLink.step hs3 (.single hs4)))
                  have hc2_lt : pc2 < 2 ^ 31 := by omega
                  have hbodySafe' : StmtSafe linkTable stH4.readable stH4.writable body curEnv stH4.mem := by
                    simp only [stH4, stH3, stH2, stH1, setSlotReg, hrdC, hwrC]; exact hbodySafe
                  rcases ihb (addUniqueNat iterSlot defInit) dBody cur1 cur2 rest1 rest2 pc1 pc2 stH4 curEnv hdefBody hm1 h2 hc2_lt hrunC rfl halignC hallocC hlimC hfC hbodySafe' with
                    ⟨sBody, tBody, stB, hexBody, hsBody_le, htBody_le, _, hinvB⟩
                  -- Latch: load iter, inc rax, store iter, jmp headPc
                  let envB := (evalScalarCallStmt linkTable body curEnv curSt.mem).1
                  have hiterB : envB iterSlot = BitVec.ofNat 64 base := by
                    dsimp only [envB]
                    rw [evalScalarCallStmt_preserves_unwritten linkTable body iterSlot hnw_iter curEnv curSt.mem, hiterC]
                  have hcntB : envB countSlot = BitVec.ofNat 64 cnt := by
                    dsimp only [envB]
                    rw [evalScalarCallStmt_preserves_unwritten linkTable body countSlot hnw_cnt curEnv curSt.mem, hcntC]
                  have hfB : FrameMatches numSlots (addUniqueNat iterSlot defInit) stB.rsp stB.stackMem envB :=
                    frameMatches_mono (checkStmtDefInit_mono body (addUniqueNat iterSlot defInit) dBody hdefBody) hinvB.frame
                  have hldI_B : readU64 stB.stackMem (stB.rsp + BitVec.ofNat 64 (8 * iterSlot)) =
                      BitVec.ofNat 64 base := (hfB iterSlot hiter_lt hiter_in).trans hiterB
                  have hallocB : stB.stackAlloc = frameBytes := hinvB.alloc_eq.trans hallocC
                  let stL1 : CallLinkState :=
                    { setSlotReg stB .rax (readU64 stB.stackMem (stB.rsp + BitVec.ofNat 64 (8 * iterSlot))) with
                      pc := stB.pc + 8 }
                  let stL2 : CallLinkState := { stL1 with rax := stL1.rax + 1#64, pc := stL1.pc + 3 }
                  let stL3 : CallLinkState :=
                    { stL2 with
                      stackMem := writeU64 stL2.stackMem (stL2.rsp + BitVec.ofNat 64 (8 * iterSlot)) (getSlotReg stL2 .rax),
                      pc := stL2.pc + 8 }
                  let stL4 : CallLinkState := { stL3 with pc := headPc }
                  have hl1 : StepCallLink code (fun _ => none) havoc stB stL1 :=
                    .loadSlot hinvB.halted_false (by rw [hinvB.pc_eq]; exact hdLLd) (by rw [hallocB]; omega)
                  have hl2 : StepCallLink code (fun _ => none) havoc stL1 stL2 :=
                    .incRax hinvB.halted_false (by simp only [stL1, hinvB.pc_eq]; exact hdLInc)
                  have hl3 : StepCallLink code (fun _ => none) havoc stL2 stL3 :=
                    .storeSlot hinvB.halted_false (by simp only [stL2, stL1, hinvB.pc_eq]; exact hdLSt)
                      (by simp only [stL2, stL1, setSlotReg, hallocB]; omega)
                  have hdisp_back : (BitVec.ofInt 32 (-((stmtByteLen body + 49 : Nat) : Int))).toInt =
                      -((stmtByteLen body + 49 : Nat) : Int) :=
                    bv32_ofInt_toInt_exact _ (by omega) (by omega)
                  have hl4 : StepCallLink code (fun _ => none) havoc stL3 stL4 :=
                    .jmpRel32 hinvB.halted_false (by simp only [stL3, stL2, stL1, hinvB.pc_eq]; exact hdLJmp)
                      (nextPc := headPc) (by
                        simp only [stL3, stL2, stL1, hdisp_back, hinvB.pc_eq, hc2_eq, hpc1, headPc, hlenHdr]
                        omega)
                  have hexLatch : ExecCallLinkCost code (mkLinkEnv linkTable) havoc 4 4 stB stL4 :=
                    execCallLink_none_to_cost <|
                      ExecCallLink.step hl1 (ExecCallLink.step hl2 (ExecCallLink.step hl3 (.single hl4)))
                  let envNext := updateSlot envB iterSlot (BitVec.ofNat 64 base + 1#64)
                  have hfmNext : FrameMatches numSlots (addUniqueNat iterSlot defInit) stL4.rsp stL4.stackMem envNext := by
                    dsimp only [stL4, stL3, stL2, stL1, getSlotReg, setSlotReg]
                    rw [hldI_B]
                    exact frameMatches_mono (fun x hx => mem_addUniqueNat.mpr (Or.inr hx))
                      (frameMatches_update hfB hiter_lt (by omega))
                  have hiterNext : envNext iterSlot = BitVec.ofNat 64 (base + 1) := by
                    simp [envNext, updateSlot, BitVec.ofNat_add]
                  have hcntNext : envNext countSlot = BitVec.ofNat 64 cnt := by
                    simp [envNext, updateSlot, beq_false_of_ne hci_ne, hcntB]
                  have hlimNext : stL4.stackDepth + maxCalleeCallStack linkTable body ≤ stL4.stackLimit := by
                    simp only [stL4, stL3, stL2, stL1, setSlotReg, hinvB.depth_eq, hinvB.limit_eq]; exact hlimC
                  have halignNext : stL4.rsp.toNat % 16 = 0 := by
                    simp only [stL4, stL3, stL2, stL1, setSlotReg, hinvB.rsp_eq]; exact halignC
                  have hallocNext : stL4.stackAlloc = frameBytes := by
                    simp only [stL4, stL3, stL2, stL1, setSlotReg]; exact hallocB
                  have hrdNext : stL4.readable = st.readable := hinvB.readable_eq.trans hrdC
                  have hwrNext : stL4.writable = st.writable := hinvB.writable_eq.trans hwrC
                  have hremSafe' : ForIterSafe stepEval stepSafe (base + 1) k envNext stL4.mem := by
                    change ForIterSafe stepEval stepSafe (base + 1) k envNext stB.mem
                    rw [hinvB.mem_eq]; exact hremSafe
                  rcases ihk (base + 1) stL4 envNext (by omega) hinvB.halted_false rfl halignNext hallocNext
                      hlimNext hrdNext hwrNext hfmNext hiterNext hcntNext hremSafe' with
                    ⟨sRest, tRest, finSt, hexRest, hsRest_le, htRest_le, hinvF⟩
                  refine ⟨4 + sBody + 4 + sRest, 4 + tBody + 4 + tRest, finSt,
                    ExecCallLinkCost.trans (ExecCallLinkCost.trans (ExecCallLinkCost.trans hexHead hexBody) hexLatch) hexRest,
                    ?_, ?_,
                    ⟨hinvF.halted_false, hinvF.pc_eq, ?_, ?_,
                     hinvF.rbx_eq.trans hinvB.rbx_eq, hinvF.rbp_eq.trans hinvB.rbp_eq,
                     hinvF.r12_eq.trans hinvB.r12_eq, hinvF.r13_eq.trans hinvB.r13_eq,
                     hinvF.r14_eq.trans hinvB.r14_eq, hinvF.r15_eq.trans hinvB.r15_eq,
                     hinvF.rsp_eq.trans hinvB.rsp_eq, hinvF.rsp0_eq.trans hinvB.rsp0_eq,
                     hinvF.depth_eq.trans hinvB.depth_eq, hinvF.alloc_eq.trans hinvB.alloc_eq,
                     hinvF.limit_eq.trans hinvB.limit_eq, hinvF.saved_eq.trans hinvB.saved_eq,
                     hinvF.readable_eq.trans hinvB.readable_eq, hinvF.writable_eq.trans hinvB.writable_eq,
                     hinvF.retPc_eq.trans hinvB.retPc_eq, ?_⟩⟩
                  · simp only [evalForStepBound]
                    have hrest' : sRest ≤ evalForStepBound linkTable iterSlot body (evalStmtStepBound linkTable body) (base + 1) k
                        (updateSlot (evalScalarCallStmt linkTable body curEnv curSt.mem).1 iterSlot (BitVec.ofNat 64 base + 1#64))
                        (evalScalarCallStmt linkTable body curEnv curSt.mem).2 := by
                      change sRest ≤ evalForStepBound linkTable iterSlot body (evalStmtStepBound linkTable body) (base + 1) k envNext stB.mem at hsRest_le
                      rw [hinvB.mem_eq] at hsRest_le
                      exact hsRest_le
                    dsimp only [stH4, stH3, stH2, stH1, setSlotReg] at hsBody_le
                    omega
                  · simp only [evalForInclusiveStepBound]
                    have htrest' : tRest ≤ evalForInclusiveStepBound linkTable iterSlot body (evalStmtInclusiveStepBound linkTable body) (base + 1) k
                        (updateSlot (evalScalarCallStmt linkTable body curEnv curSt.mem).1 iterSlot (BitVec.ofNat 64 base + 1#64))
                        (evalScalarCallStmt linkTable body curEnv curSt.mem).2 := by
                      change tRest ≤ evalForInclusiveStepBound linkTable iterSlot body (evalStmtInclusiveStepBound linkTable body) (base + 1) k envNext stB.mem at htRest_le
                      rw [hinvB.mem_eq] at htRest_le
                      exact htRest_le
                    dsimp only [stH4, stH3, stH2, stH1, setSlotReg] at htBody_le
                    omega
                  · have hfr := hinvF.frame
                    change FrameMatches numSlots (addUniqueNat iterSlot defInit) finSt.rsp finSt.stackMem
                      (evalForIter stepEval (base + 1) k envNext stB.mem).1 at hfr
                    rw [hinvB.mem_eq] at hfr
                    exact hfr
                  · have hmm := hinvF.mem_eq
                    change finSt.mem = (evalForIter stepEval (base + 1) k envNext stB.mem).2 at hmm
                    rw [hinvB.mem_eq] at hmm
                    exact hmm
                  · have hmB := hinvB.maxStack_le
                    have hmF := hinvF.maxStack_le
                    simp only [stL4, stL3, stL2, stL1, setSlotReg, hinvB.depth_eq] at hmF
                    exact Nat.le_trans hmF (Nat.max_le.mpr ⟨hmB, Nat.le_max_right _ _⟩)
              have hcnt0 : env0 countSlot = BitVec.ofNat 64 cnt := by
                simp only [env0, updateSlot, beq_false_of_ne hci_ne, Bool.false_eq_true, ↓reduceIte, cnt]
                exact (BitVec.eq_of_toNat_eq (by simp)).symm
              have hiter0 : env0 iterSlot = BitVec.ofNat 64 0 := by simp [env0, updateSlot]
              rcases hloop cnt 0 st0 env0 (Nat.zero_add cnt) hrun hst0_pc halign halloc hstack rfl rfl
                  hfm0 hiter0 hcnt0 hiterSafe with ⟨sLoop, tLoop, finSt, hexLoop, hsLoop_le, htLoop_le, hinvF⟩
              exact ⟨2 + sLoop, 2 + tLoop, finSt, ExecCallLinkCost.trans hstepInit hexLoop,
                by simp only [evalStmtStepBound]; exact Nat.add_le_add_left hsLoop_le 2,
                by simp only [evalStmtInclusiveStepBound]; exact Nat.add_le_add_left htLoop_le 2,
                hmEnd,
                ⟨hinvF.halted_false, hinvF.pc_eq,
                 frameMatches_mono (fun x hx => mem_addUniqueNat.mpr (Or.inr hx)) hinvF.frame, hinvF.mem_eq,
                 hinvF.rbx_eq, hinvF.rbp_eq, hinvF.r12_eq, hinvF.r13_eq, hinvF.r14_eq, hinvF.r15_eq,
                 hinvF.rsp_eq, hinvF.rsp0_eq, hinvF.depth_eq, hinvF.alloc_eq, hinvF.limit_eq,
                 hinvF.saved_eq, hinvF.readable_eq, hinvF.writable_eq, hinvF.retPc_eq, hinvF.maxStack_le⟩⟩
            · cases hv
      · cases hv
    · cases hv
  | pair s1 s2 ih1 ih2 =>
    intro defInit defInit' curStart curEnd restStart restEnd pcStart pcEnd st env hdef hm hv hpcEnd_lt hrun hpc halign halloc hstack hf hsafe
    have ⟨d1, hdef1, hdef2⟩ : ∃ d1, checkStmtDefInit defInit s1 = some d1 ∧ checkStmtDefInit d1 s2 = some defInit' := by
      simp only [checkStmtDefInit] at hdef
      cases h1 : checkStmtDefInit defInit s1 with
      | none => rw [h1] at hdef; cases hdef
      | some d1 => rw [h1] at hdef; exact ⟨d1, rfl, hdef⟩
    simp only [validateStmt] at hv
    cases hv1 : validateStmt numSlots linkTable s1 curStart restStart pcStart with
    | err => rw [hv1] at hv; cases hv
    | ok cur1 rest1 pc1 =>
      rw [hv1] at hv
      rcases hsafe with ⟨hs1, hs2⟩
      have hst1_lim : st.stackDepth + maxCalleeCallStack linkTable s1 ≤ st.stackLimit :=
        Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) _) hstack
      have hc1_le : pc1 ≤ pcEnd := by
        have hp1 := validateStmt_pc_exact numSlots linkTable s1 curStart cur1 restStart rest1 pcStart pc1 hv1
        have hp2 := validateStmt_pc_exact numSlots linkTable s2 cur1 curEnd rest1 restEnd pc1 pcEnd hv
        omega
      rcases ih1 defInit d1 curStart cur1 restStart rest1 pcStart pc1 st env hdef1 hm hv1 (by omega) hrun hpc halign halloc hst1_lim hf hs1 with
        ⟨steps1, total1, st1, hex1, hsteps1_le, htotal1_le, hm1, hinv1⟩
      have hst2_lim : st1.stackDepth + maxCalleeCallStack linkTable s2 ≤ st1.stackLimit := by
        rw [hinv1.depth_eq, hinv1.limit_eq]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) _) hstack
      have halign1 : st1.rsp.toNat % 16 = 0 := by rw [hinv1.rsp_eq]; exact halign
      have halloc1 : st1.stackAlloc = frameBytes := by rw [hinv1.alloc_eq]; exact halloc
      have hs2' : StmtSafe linkTable st1.readable st1.writable s2
          (evalScalarCallStmt linkTable s1 env st.mem).1 st1.mem := by
        rw [hinv1.readable_eq, hinv1.writable_eq, hinv1.mem_eq]; exact hs2
      rcases ih2 d1 defInit' cur1 curEnd rest1 restEnd pc1 pcEnd st1 (evalScalarCallStmt linkTable s1 env st.mem).1 hdef2 hm1 hv hpcEnd_lt
          hinv1.halted_false hinv1.pc_eq halign1 halloc1 hst2_lim hinv1.frame hs2' with
        ⟨steps2, total2, st2, hex2, hsteps2_le, htotal2_le, hm2, hinv2⟩
      refine ⟨steps1 + steps2, total1 + total2, st2, ExecCallLinkCost.trans hex1 hex2, ?_, ?_, hm2,
        ⟨hinv2.halted_false, hinv2.pc_eq, ?_, ?_,
         hinv2.rbx_eq.trans hinv1.rbx_eq, hinv2.rbp_eq.trans hinv1.rbp_eq,
         hinv2.r12_eq.trans hinv1.r12_eq, hinv2.r13_eq.trans hinv1.r13_eq,
         hinv2.r14_eq.trans hinv1.r14_eq, hinv2.r15_eq.trans hinv1.r15_eq,
         hinv2.rsp_eq.trans hinv1.rsp_eq, hinv2.rsp0_eq.trans hinv1.rsp0_eq,
         hinv2.depth_eq.trans hinv1.depth_eq, hinv2.alloc_eq.trans hinv1.alloc_eq,
         hinv2.limit_eq.trans hinv1.limit_eq, hinv2.saved_eq.trans hinv1.saved_eq,
         hinv2.readable_eq.trans hinv1.readable_eq, hinv2.writable_eq.trans hinv1.writable_eq,
         hinv2.retPc_eq.trans hinv1.retPc_eq, ?_⟩⟩
      · simp only [evalStmtStepBound]
        rw [hinv1.mem_eq] at hsteps2_le
        omega
      · simp only [evalStmtInclusiveStepBound]
        rw [hinv1.mem_eq] at htotal2_le
        omega
      · simpa [evalScalarCallStmt, hinv1.mem_eq] using hinv2.frame
      · simpa [evalScalarCallStmt, hinv1.mem_eq] using hinv2.mem_eq
      · have h1 := hinv1.maxStack_le
        have h2 := hinv2.maxStack_le
        rw [hinv1.depth_eq] at h2
        simp only [maxCalleeCallStack]
        have hml := Nat.le_max_left (maxCalleeCallStack linkTable s1) (maxCalleeCallStack linkTable s2)
        have hmr := Nat.le_max_right (maxCalleeCallStack linkTable s1) (maxCalleeCallStack linkTable s2)
        exact Nat.le_trans h2 (Nat.max_le.mpr
          ⟨Nat.le_trans h1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.add_le_add_left hml _) (Nat.le_max_right _ _)⟩),
           Nat.le_trans (Nat.add_le_add_left hmr _) (Nat.le_max_right _ _)⟩)

/-- **Inclusive Generic Soundness Theorem (`validateScalarCallProg_inclusive_sound`)**:
Proves BOTH caller-only instruction budget (`callerStepBound`) AND inclusive total step budget
(`inclusiveStepBoundRaw`, charging every invoked callee's `calleeStepBound`)! -/
theorem validateScalarCallProg_inclusive_sound
    (prog : ScalarCallProg) (linkTable : List LinkEntry) (codeChunks : List (List UInt8))
    (hval : validateScalarCallProg prog linkTable codeChunks = true) :
    CallerRefinesAbstractInclusive prog linkTable codeChunks.flatten := by
  unfold validateScalarCallProg at hval
  split at hval
  · rename_i hmeta
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta
    rcases hmeta with ⟨⟨⟨⟨⟨hslots_ge4, hret_lt⟩, hfr_align⟩, hfr_bound⟩, hfr_lt⟩, hwf⟩
    cases hpro : consumeBytesAt (prologueBytes prog.frameBytes) [] codeChunks 0 with
    | err => rw [hpro] at hval; simp at hval
    | ok cur1 rest1 pc1 =>
      rw [hpro] at hval; dsimp only at hval
      cases hbody : validateStmt prog.numSlots linkTable prog.body cur1 rest1 pc1 with
      | err => rw [hbody] at hval; simp at hval
      | ok cur2 rest2 pc2 =>
        rw [hbody] at hval; dsimp only at hval
        cases hepi : consumeBytesAt (epilogueBytes prog.retSlot prog.frameBytes) cur2 rest2 pc2 with
        | err => rw [hepi] at hval; simp at hval
        | ok cur3 rest3 pc3 =>
          rw [hepi] at hval
          let code := codeChunks.flatten
          have hm0 : CursorMatches code [] codeChunks 0 := ⟨by simp [code], Nat.zero_le _⟩
          rcases cursorMatches_consumeAt hm0 hpro with ⟨hbPro, hm1, hpc1, _⟩
          have hm2 : CursorMatches code cur2 rest2 pc2 :=
            validateStmt_cursor_mono prog.body cur1 cur2 rest1 rest2 pc1 pc2 hm1 hbody
          rcases cursorMatches_consumeAt hm2 hepi with ⟨hbEpi, _, hpc3, hc3_lt⟩
          have hc2_lt : pc2 < 2 ^ 31 := by
            have hlenEpi : (epilogueBytes prog.retSlot prog.frameBytes).length = 17 := rfl
            omega
          -- Split prologue bytes: push rbx (1) + sub rsp (7) + store rdi/rsi/rdx/rcx (4x8)
          have hbPro' : hasBytesAt code 0
              ([0x53] ++ (([0x48, 0x81, 0xec] ++ u32le prog.frameBytes) ++
                (storeSlotBytes .rdi 0 ++ (storeSlotBytes .rsi 1 ++
                  (storeSlotBytes .rdx 2 ++ storeSlotBytes .rcx 3))))) := by
            simpa [List.append_assoc] using hbPro
          rcases hasBytesAt_append.mp hbPro' with ⟨hbPush, hbP1⟩
          rcases hasBytesAt_append.mp hbP1 with ⟨hbSub, hbP2⟩
          rcases hasBytesAt_append.mp hbP2 with ⟨hbS0, hbP3⟩
          rcases hasBytesAt_append.mp hbP3 with ⟨hbS1, hbP4⟩
          rcases hasBytesAt_append.mp hbP4 with ⟨hbS2, hbS3⟩
          -- Split epilogue bytes: loadSlot rax retSlot (8) + add rsp (7) + pop rbx (1) + ret (1)
          have hbEpi' : hasBytesAt code pc2
              (loadSlotBytes .rax prog.retSlot ++ (([0x48, 0x81, 0xc4] ++ u32le prog.frameBytes) ++
                ([0x5b] ++ [0xc3]))) := by
            simpa [List.append_assoc] using hbEpi
          rcases hasBytesAt_append.mp hbEpi' with ⟨hbE1, hbE234⟩
          rcases hasBytesAt_append.mp hbE234 with ⟨hbE2, hbE34⟩
          rcases hasBytesAt_append.mp hbE34 with ⟨hbE3, hbE4⟩
          -- Intro ABI quantification (universally over arbitrary pre-existing `stackMem0 : Mem`!)
          intro init writable stackLimit stackMem0 havoc halign hstack hsafe
          rcases hsafe with ⟨hprogDef, hbodySafe⟩
          have ⟨dEnd, hdefBody, hret_def⟩ : ∃ dEnd, checkStmtDefInit [0, 1, 2, 3] prog.body = some dEnd ∧ prog.retSlot ∈ dEnd := by
            unfold checkProgDefInit at hprogDef
            cases hd : checkStmtDefInit [0, 1, 2, 3] prog.body with
            | none => rw [hd] at hprogDef; cases hprogDef
            | some dEnd => rw [hd] at hprogDef; exact ⟨dEnd, rfl, List.contains_iff_mem.mp hprogDef⟩
          have hsub_len : ([0x48, 0x81, 0xec] ++ u32le prog.frameBytes).length = 7 := rfl
          have hadd_len : ([0x48, 0x81, 0xc4] ++ u32le prog.frameBytes).length = 7 := rfl
          have hpro_len : (prologueBytes prog.frameBytes).length = 40 := rfl
          have hdPush : decodeCallLinkAt code 0 = some (.pushRbx, 1) := by
            unfold decodeCallLinkAt; rw [hbPush]; rfl
          have hdSub : decodeCallLinkAt code 1 = some (.subRspImm32 prog.frameBytes, 7) := by
            have h1 : 0 + ([0x53] : List UInt8).length = 1 := rfl
            rw [h1] at hbSub
            unfold decodeCallLinkAt; rw [hbSub]
            have hle := leBytesToU32_u32le prog.frameBytes (by omega)
            have hmod : (BitVec.ofNat 32 prog.frameBytes).toNat = prog.frameBytes := by
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show prog.frameBytes < 2 ^ 32 by omega)]
            simp only [u32le, List.cons_append, List.nil_append, decodeCallLinkBytes, decodeRexW,
              decodeRexW81, hle, hmod]
          have hdS0 : decodeCallLinkAt code 8 = some (.storeSlot .rdi 0, 8) := by
            have h8 : 0 + ([0x53] : List UInt8).length + ([0x48, 0x81, 0xec] ++ u32le prog.frameBytes).length = 8 := rfl
            rw [h8] at hbS0
            exact decode_storeSlot hbS0 (by omega)
          have hdS1 : decodeCallLinkAt code 16 = some (.storeSlot .rsi 8, 8) := by
            have h16 : 0 + ([0x53] : List UInt8).length + ([0x48, 0x81, 0xec] ++ u32le prog.frameBytes).length +
                (storeSlotBytes .rdi 0).length = 16 := rfl
            rw [h16] at hbS1
            exact decode_storeSlot hbS1 (by omega)
          have hdS2 : decodeCallLinkAt code 24 = some (.storeSlot .rdx 16, 8) := by
            have h24 : 0 + ([0x53] : List UInt8).length + ([0x48, 0x81, 0xec] ++ u32le prog.frameBytes).length +
                (storeSlotBytes .rdi 0).length + (storeSlotBytes .rsi 1).length = 24 := rfl
            rw [h24] at hbS2
            exact decode_storeSlot hbS2 (by omega)
          have hdS3 : decodeCallLinkAt code 32 = some (.storeSlot .rcx 24, 8) := by
            have h32 : 0 + ([0x53] : List UInt8).length + ([0x48, 0x81, 0xec] ++ u32le prog.frameBytes).length +
                (storeSlotBytes .rdi 0).length + (storeSlotBytes .rsi 1).length + (storeSlotBytes .rdx 2).length = 32 := rfl
            rw [h32] at hbS3
            exact decode_storeSlot hbS3 (by omega)
          have hstack_pro : 8 + prog.frameBytes ≤ stackLimit := by
            unfold staticStackBound at hstack; omega
          let stP0 : CallLinkState := initCallLinkState init writable stackLimit stackMem0
          let stP1 : CallLinkState :=
            { stP0 with rsp := stP0.rsp - 8#64, stackDepth := 8, maxStackUsed := 8, savedRbx := [stP0.rbx], pc := 1 }
          let stP2 : CallLinkState :=
            { stP1 with rsp := stP1.rsp - BitVec.ofNat 64 prog.frameBytes, stackDepth := 8 + prog.frameBytes, stackAlloc := prog.frameBytes, maxStackUsed := 8 + prog.frameBytes, pc := 8 }
          let stP3 : CallLinkState :=
            { stP2 with stackMem := writeU64 stP2.stackMem (stP2.rsp + BitVec.ofNat 64 0) stP2.rdi, pc := 16 }
          let stP4 : CallLinkState :=
            { stP3 with stackMem := writeU64 stP3.stackMem (stP3.rsp + BitVec.ofNat 64 8) stP3.rsi, pc := 24 }
          let stP5 : CallLinkState :=
            { stP4 with stackMem := writeU64 stP4.stackMem (stP4.rsp + BitVec.ofNat 64 16) stP4.rdx, pc := 32 }
          let stP6 : CallLinkState :=
            { stP5 with stackMem := writeU64 stP5.stackMem (stP5.rsp + BitVec.ofNat 64 24) stP5.rcx, pc := 40 }
          have hp1 : StepCallLink code (fun _ => none) havoc stP0 stP1 := by
            simpa [stP0, stP1] using StepCallLink.pushRbx (code := code) (linkEnv := fun _ => none)
              (havoc := havoc) (st := stP0) rfl hdPush (by simp [stP0]; omega)
          have hp2 : StepCallLink code (fun _ => none) havoc stP1 stP2 := by
            have hm : Nat.max 8 (8 + prog.frameBytes) = 8 + prog.frameBytes := Nat.max_eq_right (by omega)
            simpa [stP1, stP2, stP0, hm, Nat.zero_add] using StepCallLink.subRspImm32 (code := code) (linkEnv := fun _ => none)
              (havoc := havoc) (st := stP1) (imm := prog.frameBytes) rfl hdSub (by simp [stP1, stP0]; omega)
          have hp3 : StepCallLink code (fun _ => none) havoc stP2 stP3 := by
            simpa [stP2, stP3] using StepCallLink.storeSlot (code := code) (linkEnv := fun _ => none)
              (havoc := havoc) (st := stP2) (r := .rdi) (disp := 0) rfl hdS0 (by simp [stP2]; omega)
          have hp4 : StepCallLink code (fun _ => none) havoc stP3 stP4 := by
            simpa [stP3, stP4] using StepCallLink.storeSlot (code := code) (linkEnv := fun _ => none)
              (havoc := havoc) (st := stP3) (r := .rsi) (disp := 8) rfl hdS1 (by simp [stP3, stP2]; omega)
          have hp5 : StepCallLink code (fun _ => none) havoc stP4 stP5 := by
            simpa [stP4, stP5] using StepCallLink.storeSlot (code := code) (linkEnv := fun _ => none)
              (havoc := havoc) (st := stP4) (r := .rdx) (disp := 16) rfl hdS2 (by simp [stP4, stP3, stP2]; omega)
          have hp6 : StepCallLink code (fun _ => none) havoc stP5 stP6 := by
            simpa [stP5, stP6] using StepCallLink.storeSlot (code := code) (linkEnv := fun _ => none)
              (havoc := havoc) (st := stP5) (r := .rcx) (disp := 24) rfl hdS3 (by simp [stP5, stP4, stP3, stP2]; omega)
          have hexPro : ExecCallLinkCost code (mkLinkEnv linkTable) havoc 6 6 stP0 stP6 :=
            execCallLink_none_to_cost <|
              ExecCallLink.step hp1 (ExecCallLink.step hp2
                (ExecCallLink.step hp3 (ExecCallLink.step hp4 (ExecCallLink.step hp5 (.single hp6)))))
          let rspF := init.rsp0 - 8#64 - BitVec.ofNat 64 prog.frameBytes
          have hfm_empty : FrameMatches prog.numSlots [] rspF stackMem0 (fun _ => 0#64) :=
            fun _ _ h => absurd h (List.not_mem_nil)
          have hfm_0 := frameMatches_update hfm_empty (dst := 0) (v := init.rdi) (by omega) (by omega)
          have hfm_1 := frameMatches_update hfm_0 (dst := 1) (v := init.rsi) (by omega) (by omega)
          have hfm_2 := frameMatches_update hfm_1 (dst := 2) (v := init.rdx) (by omega) (by omega)
          have hfm_3 := frameMatches_update hfm_2 (dst := 3) (v := init.rcx) (by omega) (by omega)
          have hfm_init : FrameMatches prog.numSlots [0, 1, 2, 3] rspF
              (writeU64 (writeU64 (writeU64 (writeU64 stackMem0 (rspF + BitVec.ofNat 64 0) init.rdi)
                (rspF + BitVec.ofNat 64 8) init.rsi) (rspF + BitVec.ofNat 64 16) init.rdx)
                (rspF + BitVec.ofNat 64 24) init.rcx)
              (initSlotEnv init.rdi init.rsi init.rdx init.rcx) := by
            intro s hs hmem
            have hmem3 : s ∈ addUniqueNat 3 (addUniqueNat 2 (addUniqueNat 1 (addUniqueNat 0 []))) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with rfl | rfl | rfl | rfl <;> decide
            have h := hfm_3 s hs hmem3
            have henv : updateSlot (updateSlot (updateSlot (updateSlot (fun _ => 0#64) 0 init.rdi) 1 init.rsi) 2 init.rdx) 3 init.rcx s =
                initSlotEnv init.rdi init.rsi init.rdx init.rcx s := by
              match s with
              | 0 | 1 | 2 | 3 | _ + 4 => rfl
            rw [henv] at h
            exact h
          have halignF : rspF.toNat % 16 = 0 := rsp_aligned_after_prologue init.rsp0 prog.frameBytes halign hfr_align
          have hpc_after_pro : stP6.pc = pc1 := by
            simp [stP6, hpc1]
          rcases validateStmt_sound (code := code) (havoc := havoc) hfr_bound hfr_lt hwf
              prog.body [0, 1, 2, 3] dEnd cur1 cur2 rest1 rest2 pc1 pc2 stP6 (initSlotEnv init.rdi init.rsi init.rdx init.rcx) hdefBody hm1 hbody hc2_lt
              rfl hpc_after_pro halignF (by simp [stP6, stP5, stP4, stP3, stP2])
              (by simp only [stP6, stP5, stP4, stP3, stP2, stP1, stP0, initCallLinkState]; unfold staticStackBound at hstack; omega)
              hfm_init hbodySafe with ⟨sBody, tBody, stB, hexBody, hsBody_le, htBody_le, _, hinvB⟩
          -- Execute epilogue: loadSlot retSlot, add rsp, pop rbx, ret
          have hdE1 : decodeCallLinkAt code stB.pc = some (.loadSlot .rax (8 * prog.retSlot), 8) := by
            rw [hinvB.pc_eq]; exact decode_loadSlot hbE1 (by omega)
          have hdE2 : decodeCallLinkAt code (stB.pc + 8) = some (.addRspImm32 prog.frameBytes, 7) := by
            unfold decodeCallLinkAt
            have hlenLd : (loadSlotBytes .rax prog.retSlot).length = 8 := rfl
            rw [hinvB.pc_eq, ← hlenLd, hbE2]
            have hle := leBytesToU32_u32le prog.frameBytes (by omega)
            have hmod : (BitVec.ofNat 32 prog.frameBytes).toNat = prog.frameBytes := by
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show prog.frameBytes < 2 ^ 32 by omega)]
            simp only [u32le, List.cons_append, List.nil_append, decodeCallLinkBytes, decodeRexW,
              decodeRexW81, hle, hmod]
          have hdE3 : decodeCallLinkAt code (stB.pc + 8 + 7) = some (.popRbx, 1) := by
            unfold decodeCallLinkAt
            have hlenLd : (loadSlotBytes .rax prog.retSlot).length = 8 := rfl
            rw [hinvB.pc_eq, ← hlenLd, ← hadd_len, hbE3]; rfl
          have hdE4 : decodeCallLinkAt code (stB.pc + 8 + 7 + 1) = some (.ret, 1) := by
            unfold decodeCallLinkAt
            have hlenLd : (loadSlotBytes .rax prog.retSlot).length = 8 := rfl
            have hlenPop : ([0x5b] : List UInt8).length = 1 := rfl
            rw [hinvB.pc_eq, ← hlenLd, ← hadd_len, ← hlenPop, hbE4]; rfl
          let stE1 : CallLinkState :=
            { setSlotReg stB .rax (readU64 stB.stackMem (stB.rsp + BitVec.ofNat 64 (8 * prog.retSlot))) with
              pc := stB.pc + 8 }
          let stE2 : CallLinkState :=
            { stE1 with rsp := stE1.rsp + BitVec.ofNat 64 prog.frameBytes,
                        stackDepth := 8, stackAlloc := 0, pc := stB.pc + 8 + 7 }
          let stE3 : CallLinkState :=
            { stE2 with rbx := init.rbx0, rsp := stE2.rsp + 8#64,
                        stackDepth := 0, savedRbx := [], pc := stB.pc + 8 + 7 + 1 }
          let stE4 : CallLinkState :=
            { stE3 with rsp := stE3.rsp + 8#64, halted := true }
          have hstB_alloc : stB.stackAlloc = prog.frameBytes := hinvB.alloc_eq
          have hstB_depth : stB.stackDepth = 8 + prog.frameBytes := hinvB.depth_eq
          have hstB_saved : stB.savedRbx = [init.rbx0] := hinvB.saved_eq
          have he1 : StepCallLink code (fun _ => none) havoc stB stE1 :=
            .loadSlot hinvB.halted_false hdE1 (by rw [hstB_alloc]; omega)
          have he2 : StepCallLink code (fun _ => none) havoc stE1 stE2 := by
            have h1 : stE1.stackDepth - prog.frameBytes = 8 := by simp [stE1, hstB_depth]
            have h2 : stE1.stackAlloc - prog.frameBytes = 0 := by simp [stE1, hstB_alloc]
            have h3 : stE1.pc + 7 = stB.pc + 8 + 7 := rfl
            simpa [stE2, h1, h2, h3] using StepCallLink.addRspImm32 (code := code)
              (linkEnv := fun _ => none) (havoc := havoc) (st := stE1) (imm := prog.frameBytes)
              hinvB.halted_false hdE2 (by simp [stE1, hstB_alloc]) (by simp [stE1, hstB_depth])
          have he3 : StepCallLink code (fun _ => none) havoc stE2 stE3 := by
            simpa [stE2, stE3, stE1] using StepCallLink.popRbx (code := code)
              (linkEnv := fun _ => none) (havoc := havoc) (st := stE2)
              (v := init.rbx0) (rest := []) hinvB.halted_false hdE3 hstB_saved rfl (by simp [stE2])
          have he4 : StepCallLink code (fun _ => none) havoc stE3 stE4 :=
            .ret hinvB.halted_false hdE4 rfl rfl rfl
          have hexEpi : ExecCallLinkCost code (mkLinkEnv linkTable) havoc 4 4 stB stE4 :=
            execCallLink_none_to_cost <|
              ExecCallLink.step he1 (ExecCallLink.step he2 (ExecCallLink.step he3 (.single he4)))
          have hexAll := ExecCallLinkCost.trans hexPro (ExecCallLinkCost.trans hexBody hexEpi)
          have hrax_final : stE4.rax =
              (evalScalarCallProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0).1 := by
            exact hinvB.frame prog.retSlot hret_lt hret_def
          have hrsp_final : stE4.rsp = init.rsp0 + 8#64 := by
            simp only [stE4, stE3, stE2, stE1, setSlotReg, hinvB.rsp_eq, stP6, stP5, stP4, stP3, stP2, stP1, stP0,
              initCallLinkState, BitVec.sub_add_cancel]
          have hmax_final : stE4.maxStackUsed ≤ staticStackBound prog linkTable := by
            have hm := hinvB.maxStack_le
            simp only [stE4, stE3, stE2, stE1, setSlotReg, stP6, stP5, stP4, stP3, stP2,
              staticStackBound] at hm ⊢
            exact Nat.le_trans hm (Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_refl _⟩)
          refine ⟨6 + (sBody + 4), 6 + (tBody + 4), stE4, hexAll,
            by simp only [callerStepBound]; exact Nat.add_le_add_left (Nat.add_le_add_right hsBody_le 4) 6,
            by simp only [inclusiveStepBoundRaw]; exact Nat.add_le_add_left (Nat.add_le_add_right htBody_le 4) 6,
            rfl, hrax_final,
            fun addr => by dsimp only [stE4, stE3, stE2, stE1, setSlotReg]; rw [hinvB.mem_eq]; rfl,
            rfl, hinvB.rbp_eq, hinvB.r12_eq, hinvB.r13_eq, hinvB.r14_eq, hinvB.r15_eq,
            hrsp_final, hinvB.retPc_eq, hmax_final⟩
  · exact Bool.noConfusion hval

/-- **THE ONE Generic Soundness Theorem (`validateScalarCallProg_sound`) — ZERO Bespoke Per-Function Lean!**
For ANY unseen `ScalarCallProg` (512 B, 2 KB, 4 KB, ...), ANY hash-bound `linkTable`, and ANY
chunked x86_64 machine code `codeChunks`:
if `validateScalarCallProg prog linkTable codeChunks = true`, then the flat machine binary
`codeChunks.flatten` refines `evalScalarCallProg`, preserves all 6 callee-saved GPRs, restores
`rsp = rsp0 + 8`, and strictly obeys `staticStackBound prog linkTable`! -/
theorem validateScalarCallProg_sound
    (prog : ScalarCallProg) (linkTable : List LinkEntry) (codeChunks : List (List UInt8))
    (hval : validateScalarCallProg prog linkTable codeChunks = true) :
    CallerRefinesAbstract prog linkTable codeChunks.flatten := by
  intro init writable stackLimit stackMem0 havoc halign hstack hsafe
  rcases validateScalarCallProg_inclusive_sound prog linkTable codeChunks hval
      init writable stackLimit stackMem0 havoc halign hstack hsafe with
    ⟨steps, _, post, hexC, hsteps_le, _, rest⟩
  exact ⟨steps, post, hexC.toExecCallLink, hsteps_le, rest⟩

/-- **Static Stack Bound Theorem (`static_stack_bound_sound`)**:
Any non-recursive caller validated by `validateScalarCallProg` never exceeds
`staticStackBound prog linkTable = 8 + prog.frameBytes + maxCalleeCallStack linkTable prog.body`
bytes of stack across its entire execution (including callee return address + callee stack). -/
theorem static_stack_bound_sound
    (prog : ScalarCallProg) (linkTable : List LinkEntry) (codeChunks : List (List UInt8))
    (hval : validateScalarCallProg prog linkTable codeChunks = true)
    (init : MemAbiInitState) (writable : List MemRange)
    (stackMem0 : Mem)
    (havoc : Nat → CallerSavedHavoc)
    (halign : init.rsp0.toNat % 16 = 8)
    (hsafe : ProgSafe prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    ∃ (steps : Nat) (post : CallLinkState),
      ExecCallLink codeChunks.flatten (mkLinkEnv linkTable) havoc steps
        (initCallLinkState init writable (staticStackBound prog linkTable) stackMem0) post ∧
      post.halted = true ∧
      post.maxStackUsed ≤ staticStackBound prog linkTable := by
  rcases validateScalarCallProg_sound prog linkTable codeChunks hval init writable
      (staticStackBound prog linkTable) stackMem0 havoc halign (Nat.le_refl _) hsafe with
    ⟨steps, post, hex, _, hhalt, _, _, _, _, _, _, _, _, _, _, hmax⟩
  exact ⟨steps, post, hex, hhalt, hmax⟩

/-! ============================================================================
    SECTION 5B: Concrete Linked-Binary Reflective Validator (`validateLinkedBinary`)
    ============================================================================ -/

/-- Valid inter-function alignment padding byte (`0x90` NOP or `0xCC` INT3 trap). -/
@[simp] def isPadByte (b : UInt8) : Bool := (b == 0x90) || (b == 0xCC)

/-- Consume `n` padding bytes (`0x90`/`0xCC`) from a chunked byte stream in strict WHNF. -/
def consumePadBytes : Nat → List UInt8 → List (List UInt8) → ScanRes
  | 0, cur, rest => .ok cur rest
  | n + 1, b :: bs, rest =>
    if isPadByte b then consumePadBytes n bs rest else .err
  | n + 1, [], rest =>
    match popFromRest rest with
    | .none => .err
    | .some b bs rs => if isPadByte b then consumePadBytes n bs rs else .err

def consumePadBytesAt (n : Nat) (cur : List UInt8) (rest : List (List UInt8))
    (pc : Nat) : ScanResPc :=
  match consumePadBytes n cur rest with
  | .err => .err
  | .ok cur' rest' =>
    let pc' := pc + n
    if pc' < 2 ^ 31 then .ok cur' rest' pc' else .err

def allPadList : List UInt8 → Bool
  | [] => true
  | b :: bs => isPadByte b && allPadList bs

def allPadChunks : List (List UInt8) → Bool
  | [] => true
  | ch :: rs => allPadList ch && allPadChunks rs

private theorem consumePadBytes_sound (n : Nat) :
    ∀ (cur : List UInt8) (rest : List (List UInt8)) (cur' : List UInt8) (rest' : List (List UInt8)),
      consumePadBytes n cur rest = .ok cur' rest' →
      ∃ pad : List UInt8, pad.length = n ∧ cur ++ rest.flatten = pad ++ (cur' ++ rest'.flatten) := by
  induction n with
  | zero =>
    intro cur rest cur' rest' h
    simp only [consumePadBytes, ScanRes.ok.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], rfl, by simp⟩
  | succ k ih =>
    intro cur rest cur' rest' h
    cases cur with
    | cons b bs =>
      simp only [consumePadBytes] at h
      cases hp : isPadByte b with
      | false => rw [hp] at h; simp at h
      | true =>
        rw [hp] at h; simp only [↓reduceIte] at h
        rcases ih bs rest cur' rest' h with ⟨pad, hlen, hflat⟩
        exact ⟨b :: pad, by simp [hlen], by simp only [List.cons_append, hflat]⟩
    | nil =>
      simp only [consumePadBytes] at h
      cases hpop : popFromRest rest with
      | none => rw [hpop] at h; cases h
      | some b bs rs =>
        rw [hpop] at h; dsimp only at h
        cases hp : isPadByte b with
        | false => rw [hp] at h; simp at h
        | true =>
          rw [hp] at h; simp only [↓reduceIte] at h
          rcases ih bs rs cur' rest' h with ⟨pad, hlen, hflat⟩
          have hpop_eq := popFromRest_sound rest b bs rs hpop
          exact ⟨b :: pad, by simp [hlen], by simp only [List.nil_append, hpop_eq, hflat, List.cons_append]⟩

private theorem cursorMatches_consumePadAt {code : List UInt8}
    {cur cur' : List UInt8} {rest rest' : List (List UInt8)} {pc pc' n : Nat}
    (hm : CursorMatches code cur rest pc)
    (hcon : consumePadBytesAt n cur rest pc = .ok cur' rest' pc') :
    CursorMatches code cur' rest' pc' ∧ pc' = pc + n ∧ pc' < 2 ^ 31 := by
  rcases hm with ⟨hdrop, hle⟩
  unfold consumePadBytesAt at hcon
  cases hc : consumePadBytes n cur rest with
  | err => rw [hc] at hcon; cases hcon
  | ok c1 r1 =>
    rw [hc] at hcon; dsimp only at hcon
    split at hcon
    · rename_i hlt
      simp only [ScanResPc.ok.injEq] at hcon
      rcases hcon with ⟨rfl, rfl, rfl⟩
      rcases consumePadBytes_sound n cur rest c1 r1 hc with ⟨pad, hlen, hflat⟩
      have hdrop_eq : code.drop pc = pad ++ (c1 ++ r1.flatten) := by rw [hdrop, hflat]
      have hdrop' : code.drop (pc + n) = c1 ++ r1.flatten := by
        have hd := congrArg (List.drop n) hdrop_eq
        rw [List.drop_drop, ← hlen, List.drop_left] at hd
        rw [← hlen]; exact hd
      have hle' : pc + n ≤ code.length := by
        have hlen_d := congrArg List.length hdrop_eq
        simp only [List.length_drop, List.length_append, hlen] at hlen_d
        omega
      exact ⟨⟨hdrop', hle'⟩, rfl, hlt⟩
    · cases hcon

/-- 4-byte-at-a-time purely structural fast byte stream matcher accumulating `pc` directly
(ZERO `List.length`, ZERO `WellFounded.fix`, 4x shallower `nanoda_bin` stack!). -/
def consumeBytesFastPc : List UInt8 → List UInt8 → List (List UInt8) → Nat → ScanResPc
  | [], cur, rest, pc => if pc < 2 ^ 31 then .ok cur rest pc else .err
  | e0 :: e1 :: e2 :: e3 :: es, cur, rest, pc =>
    match cur with
    | b0 :: b1 :: b2 :: b3 :: bs =>
      if b0 == e0 then if b1 == e1 then if b2 == e2 then if b3 == e3 then
        consumeBytesFastPc es bs rest (pc + 4)
      else .err else .err else .err else .err
    | b0 :: bs =>
      if b0 == e0 then consumeBytesFastPc (e1 :: e2 :: e3 :: es) bs rest (pc + 1) else .err
    | [] =>
      match popFromRest rest with
      | .none => .err
      | .some b0 bs rs =>
        if b0 == e0 then consumeBytesFastPc (e1 :: e2 :: e3 :: es) bs rs (pc + 1) else .err
  | [e0], cur, rest, pc =>
    match cur with
    | b0 :: bs => if b0 == e0 then consumeBytesFastPc [] bs rest (pc + 1) else .err
    | [] =>
      match popFromRest rest with
      | .none => .err
      | .some b0 bs rs => if b0 == e0 then consumeBytesFastPc [] bs rs (pc + 1) else .err
  | [e0, e1], cur, rest, pc =>
    match cur with
    | b0 :: bs => if b0 == e0 then consumeBytesFastPc [e1] bs rest (pc + 1) else .err
    | [] =>
      match popFromRest rest with
      | .none => .err
      | .some b0 bs rs => if b0 == e0 then consumeBytesFastPc [e1] bs rs (pc + 1) else .err
  | [e0, e1, e2], cur, rest, pc =>
    match cur with
    | b0 :: bs => if b0 == e0 then consumeBytesFastPc [e1, e2] bs rest (pc + 1) else .err
    | [] =>
      match popFromRest rest with
      | .none => .err
      | .some b0 bs rs => if b0 == e0 then consumeBytesFastPc [e1, e2] bs rs (pc + 1) else .err

private theorem consumeBytesAt_cons_match {e b : UInt8} {es bs : List UInt8}
    {rest : List (List UInt8)} {pc : Nat} :
    consumeBytesAt (e :: es) (b :: bs) rest pc =
      if b == e then consumeBytesAt es bs rest (pc + 1) else .err := by
  unfold consumeBytesAt
  conv => lhs; rw [consumeBytes]
  cases h : (b == e) with
  | false => rfl
  | true =>
    simp only [↓reduceIte, List.length_cons]
    have hadd : pc + (es.length + 1) = (pc + 1) + es.length := by omega
    rw [hadd]

private theorem consumeBytesAt_cons_nil {e : UInt8} {es : List UInt8}
    {rest : List (List UInt8)} {pc : Nat} :
    consumeBytesAt (e :: es) [] rest pc =
      match popFromRest rest with
      | .none => .err
      | .some b bs rs => if b == e then consumeBytesAt es bs rs (pc + 1) else .err := by
  unfold consumeBytesAt
  conv => lhs; rw [consumeBytes]
  cases popFromRest rest with
  | none => rfl
  | some b bs rs =>
    dsimp only
    cases h : (b == e) with
    | false => rfl
    | true =>
      simp only [↓reduceIte, List.length_cons]
      have hadd : pc + (es.length + 1) = (pc + 1) + es.length := by omega
      rw [hadd]

private theorem consumeBytesFastPc_eq_consumeBytesAt :
    ∀ (expected cur : List UInt8) (rest : List (List UInt8)) (pc : Nat),
      consumeBytesFastPc expected cur rest pc = consumeBytesAt expected cur rest pc
  | [], cur, rest, pc => by simp [consumeBytesFastPc, consumeBytesAt, consumeBytes]
  | [e0], cur, rest, pc => by
    unfold consumeBytesFastPc
    cases cur with
    | nil =>
      dsimp only; rw [consumeBytesAt_cons_nil]; cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact consumeBytesFastPc_eq_consumeBytesAt [] bs rs (pc + 1)
    | cons b bs =>
      dsimp only; rw [consumeBytesAt_cons_match]; cases (b == e0) <;> first | rfl | exact consumeBytesFastPc_eq_consumeBytesAt [] bs rest (pc + 1)
  | [e0, e1], cur, rest, pc => by
    unfold consumeBytesFastPc
    cases cur with
    | nil =>
      dsimp only; rw [consumeBytesAt_cons_nil]; cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact consumeBytesFastPc_eq_consumeBytesAt [e1] bs rs (pc + 1)
    | cons b bs =>
      dsimp only; rw [consumeBytesAt_cons_match]; cases (b == e0) <;> first | rfl | exact consumeBytesFastPc_eq_consumeBytesAt [e1] bs rest (pc + 1)
  | [e0, e1, e2], cur, rest, pc => by
    unfold consumeBytesFastPc
    cases cur with
    | nil =>
      dsimp only; rw [consumeBytesAt_cons_nil]; cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact consumeBytesFastPc_eq_consumeBytesAt [e1, e2] bs rs (pc + 1)
    | cons b bs =>
      dsimp only; rw [consumeBytesAt_cons_match]; cases (b == e0) <;> first | rfl | exact consumeBytesFastPc_eq_consumeBytesAt [e1, e2] bs rest (pc + 1)
  | e0 :: e1 :: e2 :: e3 :: es, cur, rest, pc => by
    unfold consumeBytesFastPc
    match cur with
    | [] =>
      dsimp only; rw [consumeBytesAt_cons_nil]; cases popFromRest rest with
      | none => rfl
      | some b bs rs => dsimp only; cases (b == e0) <;> first | rfl | exact consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) bs rs (pc + 1)
    | [b0] =>
      dsimp only; rw [consumeBytesAt_cons_match]; cases (b0 == e0) <;> first | rfl | exact consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) [] rest (pc + 1)
    | [b0, b1] =>
      dsimp only; rw [consumeBytesAt_cons_match]; cases (b0 == e0) <;> first | rfl | exact consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) [b1] rest (pc + 1)
    | [b0, b1, b2] =>
      dsimp only; rw [consumeBytesAt_cons_match]; cases (b0 == e0) <;> first | rfl | exact consumeBytesFastPc_eq_consumeBytesAt (e1 :: e2 :: e3 :: es) [b1, b2] rest (pc + 1)
    | b0 :: b1 :: b2 :: b3 :: bs =>
      dsimp only
      rw [consumeBytesAt_cons_match]; cases (b0 == e0); · rfl
      simp only [↓reduceIte]; rw [consumeBytesAt_cons_match]; cases (b1 == e1); · rfl
      simp only [↓reduceIte]; rw [consumeBytesAt_cons_match]; cases (b2 == e2); · rfl
      simp only [↓reduceIte]; rw [consumeBytesAt_cons_match]; cases (b3 == e3); · rfl
      simp only [↓reduceIte]
      have h4 : pc + 4 = pc + 1 + 1 + 1 + 1 := by omega
      rw [h4]
      exact consumeBytesFastPc_eq_consumeBytesAt es bs rest _

/-- Stream-validate all linked callees in strictly non-overlapping ascending `targetOff` order,
requiring valid `0x90`/`0xCC` padding between caller/callees and exact `lc.calleeBytes` at `lc.targetOff`,
plus optional trailing `0x90`/`0xCC` padding to the end of `linkedImageChunks`. -/
def validateCalleesStream :
    List LinkedCallee → List UInt8 → List (List UInt8) → Nat → Bool
  | [], cur, rest, _ => allPadList cur && allPadChunks rest
  | lc :: lcs, cur, rest, pc =>
    if pc ≤ lc.targetOff then
      match consumePadBytesAt (lc.targetOff - pc) cur rest pc with
      | .err => false
      | .ok cur1 rest1 pc1 =>
        match consumeBytesFastPc lc.calleeBytes cur1 rest1 pc1 with
        | .err => false
        | .ok cur2 rest2 pc2 => validateCalleesStream lcs cur2 rest2 pc2
    else false

private theorem validateCalleesStream_sound {linkedImage : List UInt8} :
    ∀ (callees : List LinkedCallee) (cur : List UInt8) (rest : List (List UInt8)) (pc : Nat),
      CursorMatches linkedImage cur rest pc →
      validateCalleesStream callees cur rest pc = true →
      ∀ lc ∈ callees, hasBytesAt linkedImage lc.targetOff lc.calleeBytes := by
  intro callees
  induction callees with
  | nil => intro _ _ _ _ _ lc hmem; cases hmem
  | cons lc lcs ih =>
    intro cur rest pc hm hval lc' hmem
    simp only [validateCalleesStream] at hval
    split at hval
    · rename_i hle
      cases hpad : consumePadBytesAt (lc.targetOff - pc) cur rest pc with
      | err => rw [hpad] at hval; simp at hval
      | ok cur1 rest1 pc1 =>
        rw [hpad] at hval; dsimp only at hval
        cases hcb : consumeBytesFastPc lc.calleeBytes cur1 rest1 pc1 with
        | err => rw [hcb] at hval; simp at hval
        | ok cur2 rest2 pc2 =>
          rw [hcb] at hval
          rw [consumeBytesFastPc_eq_consumeBytesAt] at hcb
          rcases cursorMatches_consumePadAt hm hpad with ⟨hm1, hpc1, _⟩
          have hpc1_eq : pc1 = lc.targetOff := by omega
          rcases cursorMatches_consumeAt hm1 hcb with ⟨hbytes, hm2, _, _⟩
          rw [hpc1_eq] at hbytes
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact hbytes
          · exact ih cur2 rest2 pc2 hm2 hval lc' hrest
    · exact Bool.noConfusion hval

/-- Single-pass prefix validator for a caller inside a larger `linkedImageChunks` stream. -/
def validateCallerPrefix (prog : ScalarCallProg) (linkTable : List LinkEntry)
    (codeChunks : List (List UInt8)) : ScanResPc :=
  if 4 ≤ prog.numSlots &&
     prog.retSlot < prog.numSlots &&
     prog.frameBytes % 16 == 0 &&
     8 * prog.numSlots ≤ prog.frameBytes &&
     prog.frameBytes < 2 ^ 31 &&
     linkTableWellFormed linkTable then
    match consumeBytesAt (prologueBytes prog.frameBytes) [] codeChunks 0 with
    | .ok cur1 rest1 pc1 =>
      match validateStmt prog.numSlots linkTable prog.body cur1 rest1 pc1 with
      | .ok cur2 rest2 pc2 =>
        consumeBytesAt (epilogueBytes prog.retSlot prog.frameBytes) cur2 rest2 pc2
      | .err => .err
    | .err => .err
  else .err

private theorem validateCallArgs_unique_bytes {codeA codeB : List UInt8} {numSlots : Nat} :
    ∀ (regs : List SlotReg) (args : List Nat)
      (cA cA' cB cB' : List UInt8) (rA rA' rB rB' : List (List UInt8)) (pc pcA' pcB' : Nat),
      CursorMatches codeA cA rA pc →
      CursorMatches codeB cB rB pc →
      validateCallArgs numSlots regs args cA rA pc = .ok cA' rA' pcA' →
      validateCallArgs numSlots regs args cB rB pc = .ok cB' rB' pcB' →
      pcA' = pcB' ∧ ∃ bs : List UInt8, bs.length = pcA' - pc ∧
        hasBytesAt codeA pc bs ∧ hasBytesAt codeB pc bs := by
  intro regs
  induction regs with
  | nil =>
    intro args cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' _ _ hA hB
    cases args with
    | nil =>
      simp only [validateCallArgs, ScanResPc.ok.injEq] at hA hB
      rcases hA with ⟨_, _, rfl⟩; rcases hB with ⟨_, _, rfl⟩
      exact ⟨rfl, [], by simp, hasBytesAt_nil _ _, hasBytesAt_nil _ _⟩
    | cons _ _ => simp [validateCallArgs] at hA
  | cons r rs ih =>
    intro args cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    cases args with
    | nil =>
      simp only [validateCallArgs, ScanResPc.ok.injEq] at hA hB
      rcases hA with ⟨_, _, rfl⟩; rcases hB with ⟨_, _, rfl⟩
      exact ⟨rfl, [], by simp, hasBytesAt_nil _ _, hasBytesAt_nil _ _⟩
    | cons s ss =>
      simp only [validateCallArgs] at hA hB
      split at hA
      · rename_i hs
        simp only [hs, ↓reduceIte] at hB
        cases hcA : consumeBytesAt (loadSlotBytes r s) cA rA pc with
        | err => rw [hcA] at hA; cases hA
        | ok cA1 rA1 pcA1 =>
          rw [hcA] at hA
          cases hcB : consumeBytesAt (loadSlotBytes r s) cB rB pc with
          | err => rw [hcB] at hB; cases hB
          | ok cB1 rB1 pcB1 =>
            rw [hcB] at hB
            rcases cursorMatches_consumeAt hmA hcA with ⟨hbA1, hmA1, hpcA1, _⟩
            rcases cursorMatches_consumeAt hmB hcB with ⟨hbB1, hmB1, hpcB1, _⟩
            have hpc1_eq : pcA1 = pcB1 := by rw [hpcA1, hpcB1]
            subst hpc1_eq
            rcases ih ss cA1 cA' cB1 cB' rA1 rA' rB1 rB' pcA1 pcA' pcB' hmA1 hmB1 hA hB with
              ⟨hpc_eq, bs2, hbs2_len, hbA2, hbB2⟩
            refine ⟨hpc_eq, loadSlotBytes r s ++ bs2, ?_,
              hasBytesAt_append.mpr ⟨hbA1, by rw [← hpcA1]; exact hbA2⟩,
              hasBytesAt_append.mpr ⟨hbB1, by rw [← hpcB1]; exact hbB2⟩⟩
            have hge : pcA1 ≤ pcA' := by
              have := validateCallArgs_pc numSlots rs ss cA1 cA' rA1 rA' pcA1 pcA' hA; omega
            simp only [List.length_append, hbs2_len, hpcA1]; omega
      · cases hA

private theorem validateStmt_unique_bytes {codeA codeB : List UInt8} {numSlots : Nat}
    {linkTable : List LinkEntry} :
    ∀ (stmt : ScalarCallStmt)
      (cA cA' cB cB' : List UInt8) (rA rA' rB rB' : List (List UInt8)) (pc pcA' pcB' : Nat),
      CursorMatches codeA cA rA pc →
      CursorMatches codeB cB rB pc →
      validateStmt numSlots linkTable stmt cA rA pc = .ok cA' rA' pcA' →
      validateStmt numSlots linkTable stmt cB rB pc = .ok cB' rB' pcB' →
      pcA' = pcB' ∧ ∃ bs : List UInt8, bs.length = pcA' - pc ∧
        hasBytesAt codeA pc bs ∧ hasBytesAt codeB pc bs := by
  intro stmt
  induction stmt with
  | nop =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' _ _ hA hB
    simp only [validateStmt, ScanResPc.ok.injEq] at hA hB
    rcases hA with ⟨_, _, rfl⟩; rcases hB with ⟨_, _, rfl⟩
    exact ⟨rfl, [], by simp, hasBytesAt_nil _ _, hasBytesAt_nil _ _⟩
  | setConst dst imm =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    simp only [validateStmt] at hA hB
    split at hA
    · rename_i hc; simp only [hc, ↓reduceIte] at hB
      rcases cursorMatches_consumeAt hmA hA with ⟨hbA, _, hpcA, _⟩
      rcases cursorMatches_consumeAt hmB hB with ⟨hbB, _, hpcB, _⟩
      exact ⟨by omega, _, by omega, hbA, hbB⟩
    · cases hA
  | copy dst src =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    simp only [validateStmt] at hA hB
    split at hA
    · rename_i hc; simp only [hc, ↓reduceIte] at hB
      rcases cursorMatches_consumeAt hmA hA with ⟨hbA, _, hpcA, _⟩
      rcases cursorMatches_consumeAt hmB hB with ⟨hbB, _, hpcB, _⟩
      exact ⟨by omega, _, by omega, hbA, hbB⟩
    · cases hA
  | binOp op dst lhs rhs =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    simp only [validateStmt] at hA hB
    split at hA
    · rename_i hc; simp only [hc, ↓reduceIte] at hB
      rcases cursorMatches_consumeAt hmA hA with ⟨hbA, _, hpcA, _⟩
      rcases cursorMatches_consumeAt hmB hB with ⟨hbB, _, hpcB, _⟩
      exact ⟨by omega, _, by omega, hbA, hbB⟩
    · cases hA
  | load w dst base idx =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    simp only [validateStmt] at hA hB
    split at hA
    · rename_i hc; simp only [hc, ↓reduceIte] at hB
      rcases cursorMatches_consumeAt hmA hA with ⟨hbA, _, hpcA, _⟩
      rcases cursorMatches_consumeAt hmB hB with ⟨hbB, _, hpcB, _⟩
      exact ⟨by omega, _, by omega, hbA, hbB⟩
    · cases hA
  | call dst calleeIdx calleeHash args =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    simp only [validateStmt] at hA hB
    split at hA
    · rename_i hc; simp only [hc, ↓reduceIte] at hB
      cases hget : linkTable[calleeIdx]? with
      | none => rw [hget] at hA; simp at hA
      | some e =>
        rw [hget] at hA hB; simp only at hA hB
        split at hA
        · rename_i hhc; simp only [hhc, ↓reduceIte] at hB
          cases hmaA : validateCallArgs numSlots callArgRegs args cA rA pc with
          | err => rw [hmaA] at hA; simp at hA
          | ok cA1 rA1 pcA1 =>
            rw [hmaA] at hA; dsimp only at hA
            cases hmaB : validateCallArgs numSlots callArgRegs args cB rB pc with
            | err => rw [hmaB] at hB; simp at hB
            | ok cB1 rB1 pcB1 =>
              rw [hmaB] at hB; dsimp only at hB
              rcases validateCallArgs_unique_bytes callArgRegs args cA cA1 cB cB1 rA rA1 rB rB1 pc pcA1 pcB1 hmA hmB hmaA hmaB with
                ⟨hpc1_eq, bs1, hbs1_len, hbA1, hbB1⟩
              subst hpc1_eq
              have hmA1 : CursorMatches codeA cA1 rA1 pcA1 := by
                have aux : ∀ regs as c0 c0' r0 r0' p0 p0', CursorMatches codeA c0 r0 p0 →
                    validateCallArgs numSlots regs as c0 r0 p0 = .ok c0' r0' p0' → CursorMatches codeA c0' r0' p0' := by
                  intro regs; induction regs with
                  | nil => intro as c0 c0' r0 r0' p0 p0' hm0 h0; cases as <;> simp_all [validateCallArgs]
                  | cons r rs ih =>
                    intro as c0 c0' r0 r0' p0 p0' hm0 h0
                    cases as with
                    | nil => simp only [validateCallArgs, ScanResPc.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl, rfl⟩; exact hm0
                    | cons s ss =>
                      simp only [validateCallArgs] at h0; split at h0
                      · cases hc0 : consumeBytesAt _ c0 r0 p0 with
                        | err => rw [hc0] at h0; simp at h0
                        | ok cm rm pm => rw [hc0] at h0; exact ih ss cm c0' rm r0' pm p0' (cursorMatches_consumeAt hm0 hc0).2.1 h0
                      · cases h0
                exact aux callArgRegs args cA cA1 rA rA1 pc pcA1 hmA hmaA
              have hmB1 : CursorMatches codeB cB1 rB1 pcA1 := by
                have aux : ∀ regs as c0 c0' r0 r0' p0 p0', CursorMatches codeB c0 r0 p0 →
                    validateCallArgs numSlots regs as c0 r0 p0 = .ok c0' r0' p0' → CursorMatches codeB c0' r0' p0' := by
                  intro regs; induction regs with
                  | nil => intro as c0 c0' r0 r0' p0 p0' hm0 h0; cases as <;> simp_all [validateCallArgs]
                  | cons r rs ih =>
                    intro as c0 c0' r0 r0' p0 p0' hm0 h0
                    cases as with
                    | nil => simp only [validateCallArgs, ScanResPc.ok.injEq] at h0; rcases h0 with ⟨rfl, rfl, rfl⟩; exact hm0
                    | cons s ss =>
                      simp only [validateCallArgs] at h0; split at h0
                      · cases hc0 : consumeBytesAt _ c0 r0 p0 with
                        | err => rw [hc0] at h0; simp at h0
                        | ok cm rm pm => rw [hc0] at h0; exact ih ss cm c0' rm r0' pm p0' (cursorMatches_consumeAt hm0 hc0).2.1 h0
                      · cases h0
                exact aux callArgRegs args cB cB1 rB rB1 pc pcA1 hmB hmaB
              split at hA
              · rename_i hlt; simp only [hlt, ↓reduceIte] at hB
                rcases cursorMatches_consumeAt hmA1 hA with ⟨hbA2, _, hpcA2, _⟩
                rcases cursorMatches_consumeAt hmB1 hB with ⟨hbB2, _, hpcB2, _⟩
                have hpc1_ge : pc ≤ pcA1 := by
                  have := validateCallArgs_pc numSlots callArgRegs args cA cA1 rA rA1 pc pcA1 hmaA; omega
                refine ⟨by omega, bs1 ++ ([0xe8] ++ i32le ((e.targetOff : Int) - ((pcA1 + 5 : Nat) : Int)) ++ storeSlotBytes .rax dst), ?_,
                  hasBytesAt_append.mpr ⟨hbA1, by rw [hbs1_len, Nat.add_sub_cancel' hpc1_ge]; exact hbA2⟩,
                  hasBytesAt_append.mpr ⟨hbB1, by rw [hbs1_len, Nat.add_sub_cancel' hpc1_ge]; exact hbB2⟩⟩
                simp only [List.length_append, hbs1_len, hpcA2]; omega
              · cases hA
        · cases hA
    · cases hA
  | ifNz cond t e iht ihe =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    simp only [validateStmt] at hA hB
    split at hA
    · rename_i hcond; simp only [hcond, ↓reduceIte] at hB
      split at hA
      · rename_i hlen; simp only [hlen, ↓reduceIte] at hB
        cases h1A : consumeBytesAt _ cA rA pc with
        | err => rw [h1A] at hA; simp at hA
        | ok cA1 rA1 pcA1 =>
          rw [h1A] at hA; dsimp only at hA
          cases h1B : consumeBytesAt _ cB rB pc with
          | err => rw [h1B] at hB; simp at hB
          | ok cB1 rB1 pcB1 =>
            rw [h1B] at hB; dsimp only at hB
            rcases cursorMatches_consumeAt hmA h1A with ⟨hbA1, hmA1, hpcA1, _⟩
            rcases cursorMatches_consumeAt hmB h1B with ⟨hbB1, hmB1, hpcB1, _⟩
            have h1eq : pcA1 = pcB1 := by omega
            subst h1eq
            cases h2A : validateStmt numSlots linkTable t cA1 rA1 pcA1 with
            | err => rw [h2A] at hA; simp at hA
            | ok cA2 rA2 pcA2 =>
              rw [h2A] at hA; dsimp only at hA
              cases h2B : validateStmt numSlots linkTable t cB1 rB1 pcA1 with
              | err => rw [h2B] at hB; simp at hB
              | ok cB2 rB2 pcB2 =>
                rw [h2B] at hB; dsimp only at hB
                rcases iht cA1 cA2 cB1 cB2 rA1 rA2 rB1 rB2 pcA1 pcA2 pcB2 hmA1 hmB1 h2A h2B with
                  ⟨h2eq, bs2, hbs2_len, hbA2, hbB2⟩
                subst h2eq
                have hmA2 := validateStmt_cursor_mono t cA1 cA2 rA1 rA2 pcA1 pcA2 hmA1 h2A
                have hmB2 := validateStmt_cursor_mono t cB1 cB2 rB1 rB2 pcA1 pcA2 hmB1 h2B
                split at hA
                · rename_i hc2; simp only [hc2, ↓reduceIte] at hB
                  cases h3A : consumeBytesAt _ cA2 rA2 pcA2 with
                  | err => rw [h3A] at hA; simp at hA
                  | ok cA3 rA3 pcA3 =>
                    rw [h3A] at hA; dsimp only at hA
                    cases h3B : consumeBytesAt _ cB2 rB2 pcA2 with
                    | err => rw [h3B] at hB; simp at hB
                    | ok cB3 rB3 pcB3 =>
                      rw [h3B] at hB; dsimp only at hB
                      rcases cursorMatches_consumeAt hmA2 h3A with ⟨hbA3, hmA3, hpcA3, _⟩
                      rcases cursorMatches_consumeAt hmB2 h3B with ⟨hbB3, hmB3, hpcB3, _⟩
                      have h3eq : pcA3 = pcB3 := by omega
                      subst h3eq
                      cases h4A : validateStmt numSlots linkTable e cA3 rA3 pcA3 with
                      | err => rw [h4A] at hA; simp at hA
                      | ok cA4 rA4 pcA4 =>
                        rw [h4A] at hA; dsimp only at hA
                        cases h4B : validateStmt numSlots linkTable e cB3 rB3 pcA3 with
                        | err => rw [h4B] at hB; simp at hB
                        | ok cB4 rB4 pcB4 =>
                          rw [h4B] at hB; dsimp only at hB
                          rcases ihe cA3 cA4 cB3 cB4 rA3 rA4 rB3 rB4 pcA3 pcA4 pcB4 hmA3 hmB3 h4A h4B with
                            ⟨h4eq, bs4, hbs4_len, hbA4, hbB4⟩
                          subst h4eq
                          split at hA
                          · rename_i hc4; simp only [hc4, ↓reduceIte] at hB
                            simp only [ScanResPc.ok.injEq] at hA hB
                            rcases hA with ⟨_, _, rfl⟩; rcases hB with ⟨_, _, rfl⟩
                            have hge2 : pcA1 ≤ pcA2 := by
                              have := validateStmt_pc_exact numSlots linkTable t cA1 cA2 rA1 rA2 pcA1 pcA2 h2A; omega
                            have hge4 : pcA3 ≤ pcA4 := by
                              have := validateStmt_pc_exact numSlots linkTable e cA3 cA4 rA3 rA4 pcA3 pcA4 h4A; omega
                            let bs := (loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++ i32le (stmtByteLen t + 5 : Nat)) ++
                                      (bs2 ++ (([0xe9] ++ i32le (stmtByteLen e : Nat)) ++ bs4))
                            refine ⟨rfl, bs, ?_, ?_, ?_⟩
                            · simp only [bs, List.length_append, hbs2_len, hbs4_len]
                              have hl1 : (loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++ i32le (stmtByteLen t + 5 : Nat)).length = 17 := rfl
                              have hl3 : ([0xe9] ++ i32le (stmtByteLen e : Nat)).length = 5 := rfl
                              simp only [List.length_append] at hl1 hl3 hpcA1 hpcA3
                              omega
                            · apply hasBytesAt_append.mpr; refine ⟨hbA1, ?_⟩
                              rw [← hpcA1]; apply hasBytesAt_append.mpr; refine ⟨hbA2, ?_⟩
                              rw [hbs2_len, Nat.add_sub_cancel' hge2]; apply hasBytesAt_append.mpr; refine ⟨hbA3, ?_⟩
                              rw [← hpcA3]; exact hbA4
                            · apply hasBytesAt_append.mpr; refine ⟨hbB1, ?_⟩
                              rw [← hpcB1]; apply hasBytesAt_append.mpr; refine ⟨hbB2, ?_⟩
                              rw [hbs2_len, Nat.add_sub_cancel' hge2]; apply hasBytesAt_append.mpr; refine ⟨hbB3, ?_⟩
                              rw [← hpcB3]; exact hbB4
                          · cases hA
                · cases hA
      · cases hA
    · cases hA
  | forLoop countSlot iterSlot body ihb =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    simp only [validateStmt] at hA hB
    split at hA
    · rename_i hc1; simp only [hc1, ↓reduceIte] at hB
      split at hA
      · rename_i hc2; simp only [hc2, ↓reduceIte] at hB
        cases h1A : consumeBytesAt _ cA rA pc with
        | err => rw [h1A] at hA; simp at hA
        | ok cA1 rA1 pcA1 =>
          rw [h1A] at hA; dsimp only at hA
          cases h1B : consumeBytesAt _ cB rB pc with
          | err => rw [h1B] at hB; simp at hB
          | ok cB1 rB1 pcB1 =>
            rw [h1B] at hB; dsimp only at hB
            rcases cursorMatches_consumeAt hmA h1A with ⟨hbA1, hmA1, hpcA1, _⟩
            rcases cursorMatches_consumeAt hmB h1B with ⟨hbB1, hmB1, hpcB1, _⟩
            have h1eq : pcA1 = pcB1 := by omega
            subst h1eq
            cases h2A : validateStmt numSlots linkTable body cA1 rA1 pcA1 with
            | err => rw [h2A] at hA; simp at hA
            | ok cA2 rA2 pcA2 =>
              rw [h2A] at hA; dsimp only at hA
              cases h2B : validateStmt numSlots linkTable body cB1 rB1 pcA1 with
              | err => rw [h2B] at hB; simp at hB
              | ok cB2 rB2 pcB2 =>
                rw [h2B] at hB; dsimp only at hB
                rcases ihb cA1 cA2 cB1 cB2 rA1 rA2 rB1 rB2 pcA1 pcA2 pcB2 hmA1 hmB1 h2A h2B with
                  ⟨h2eq, bs2, hbs2_len, hbA2, hbB2⟩
                subst h2eq
                have hmA2 := validateStmt_cursor_mono body cA1 cA2 rA1 rA2 pcA1 pcA2 hmA1 h2A
                have hmB2 := validateStmt_cursor_mono body cB1 cB2 rB1 rB2 pcA1 pcA2 hmB1 h2B
                split at hA
                · rename_i hc3; simp only [hc3, ↓reduceIte] at hB
                  rcases cursorMatches_consumeAt hmA2 hA with ⟨hbA3, _, hpcA3, _⟩
                  rcases cursorMatches_consumeAt hmB2 hB with ⟨hbB3, _, hpcB3, _⟩
                  have hge2 : pcA1 ≤ pcA2 := by
                    have := validateStmt_pc_exact numSlots linkTable body cA1 cA2 rA1 rA2 pcA1 pcA2 h2A; omega
                  let hdr := [0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
                             loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
                             [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (stmtByteLen body + 24 : Nat)
                  let latch := loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
                               storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le (-((stmtByteLen body + 49 : Nat) : Int))
                  refine ⟨by omega, hdr ++ (bs2 ++ latch), ?_, ?_, ?_⟩
                  · simp only [List.length_append, hbs2_len]
                    have hl1 : hdr.length = 35 := rfl
                    have hl3 : latch.length = 24 := rfl
                    change pcA1 = pc + hdr.length at hpcA1
                    change pcA' = pcA2 + latch.length at hpcA3
                    omega
                  · apply hasBytesAt_append.mpr; refine ⟨hbA1, ?_⟩
                    rw [← hpcA1]; apply hasBytesAt_append.mpr; refine ⟨hbA2, ?_⟩
                    rw [hbs2_len, Nat.add_sub_cancel' hge2]; exact hbA3
                  · apply hasBytesAt_append.mpr; refine ⟨hbB1, ?_⟩
                    rw [← hpcB1]; apply hasBytesAt_append.mpr; refine ⟨hbB2, ?_⟩
                    rw [hbs2_len, Nat.add_sub_cancel' hge2]; exact hbB3
                · cases hA
      · cases hA
    · cases hA
  | pair s1 s2 ih1 ih2 =>
    intro cA cA' cB cB' rA rA' rB rB' pc pcA' pcB' hmA hmB hA hB
    simp only [validateStmt] at hA hB
    cases h1A : validateStmt numSlots linkTable s1 cA rA pc with
    | err => rw [h1A] at hA; cases hA
    | ok cA1 rA1 pcA1 =>
      rw [h1A] at hA
      cases h1B : validateStmt numSlots linkTable s1 cB rB pc with
      | err => rw [h1B] at hB; cases hB
      | ok cB1 rB1 pcB1 =>
        rw [h1B] at hB
        rcases ih1 cA cA1 cB cB1 rA rA1 rB rB1 pc pcA1 pcB1 hmA hmB h1A h1B with
          ⟨h1eq, bs1, hbs1_len, hbA1, hbB1⟩
        subst h1eq
        have hmA1 := validateStmt_cursor_mono s1 cA cA1 rA rA1 pc pcA1 hmA h1A
        have hmB1 := validateStmt_cursor_mono s1 cB cB1 rB rB1 pc pcA1 hmB h1B
        rcases ih2 cA1 cA' cB1 cB' rA1 rA' rB1 rB' pcA1 pcA' pcB' hmA1 hmB1 hA hB with
          ⟨h2eq, bs2, hbs2_len, hbA2, hbB2⟩
        have hge1 : pc ≤ pcA1 := by
          have := validateStmt_pc_exact numSlots linkTable s1 cA cA1 rA rA1 pc pcA1 h1A; omega
        have hge2 : pcA1 ≤ pcA' := by
          have := validateStmt_pc_exact numSlots linkTable s2 cA1 cA' rA1 rA' pcA1 pcA' hA; omega
        refine ⟨h2eq, bs1 ++ bs2, by simp only [List.length_append, hbs1_len, hbs2_len]; omega,
          hasBytesAt_append.mpr ⟨hbA1, by rw [hbs1_len, Nat.add_sub_cancel' hge1]; exact hbA2⟩,
          hasBytesAt_append.mpr ⟨hbB1, by rw [hbs1_len, Nat.add_sub_cancel' hge1]; exact hbB2⟩⟩

/-- **Concrete Linked-Binary Reflective Validator (`validateLinkedBinary`)**:
Single-pass chunked validator (zero quadratic `++`, `O(log N)` stack depth on 8 MB `nanoda_bin`)
that simultaneously verifies:
1. `validateScalarCallProg prog (callees.map LinkedCallee.toLinkEntry) callerChunks = true`
   (including `linkTableWellFormed`),
2. `linkedImageChunks.flatten` begins with the exact `callerChunks.flatten` prefix,
3. Valid alignment padding (`0x90`/`0xCC`) separates caller and callees (and optional trailing pad),
4. Every `lc ∈ callees` has its exact `lc.calleeBytes` mapped at `lc.targetOff` inside `linkedImageChunks`. -/
def validateLinkedBinary
    (prog : ScalarCallProg)
    (callees : List LinkedCallee)
    (callerChunks : List (List UInt8))
    (linkedImageChunks : List (List UInt8)) : Bool :=
  let linkTable := callees.map LinkedCallee.toLinkEntry
  if validateScalarCallProg prog linkTable callerChunks then
    match validateCallerPrefix prog linkTable linkedImageChunks with
    | .err => false
    | .ok cur3 rest3 pc3 => validateCalleesStream callees cur3 rest3 pc3
  else false

private theorem validateLinkedBinary_implies_layout
    {prog : ScalarCallProg} {callees : List LinkedCallee}
    {callerChunks linkedImageChunks : List (List UInt8)}
    (hval : validateLinkedBinary prog callees callerChunks linkedImageChunks = true) :
    validateScalarCallProg prog (callees.map LinkedCallee.toLinkEntry) callerChunks = true ∧
    linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true ∧
    LinkedImageLayout callerChunks.flatten linkedImageChunks.flatten callees := by
  let linkTable := callees.map LinkedCallee.toLinkEntry
  unfold validateLinkedBinary at hval
  dsimp only at hval
  cases hsc : validateScalarCallProg prog linkTable callerChunks with
  | false => rw [hsc] at hval; simp at hval
  | true =>
    rw [hsc] at hval; simp only [↓reduceIte] at hval
    cases hpref : validateCallerPrefix prog linkTable linkedImageChunks with
    | err => rw [hpref] at hval; cases hval
    | ok cur3B rest3B pc3B =>
      rw [hpref] at hval
      -- Unpack `hsc` and `hpref` to establish prefix uniqueness and `CursorMatches`
      have hsc' := hsc
      unfold validateScalarCallProg at hsc'
      unfold validateCallerPrefix at hpref
      split at hsc'
      · rename_i hmeta
        simp only [hmeta, ↓reduceIte] at hpref
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta
        have hwf : linkTableWellFormed linkTable = true := hmeta.2
        cases hproA : consumeBytesAt (prologueBytes prog.frameBytes) [] callerChunks 0 with
        | err => rw [hproA] at hsc'; simp at hsc'
        | ok cur1A rest1A pc1A =>
          rw [hproA] at hsc'; dsimp only at hsc'
          cases hproB : consumeBytesAt (prologueBytes prog.frameBytes) [] linkedImageChunks 0 with
          | err => rw [hproB] at hpref; simp at hpref
          | ok cur1B rest1B pc1B =>
            rw [hproB] at hpref; dsimp only at hpref
            have hm0A : CursorMatches callerChunks.flatten [] callerChunks 0 := ⟨by simp, Nat.zero_le _⟩
            have hm0B : CursorMatches linkedImageChunks.flatten [] linkedImageChunks 0 := ⟨by simp, Nat.zero_le _⟩
            rcases cursorMatches_consumeAt hm0A hproA with ⟨hbProA, hm1A, hpc1A, _⟩
            rcases cursorMatches_consumeAt hm0B hproB with ⟨hbProB, hm1B, hpc1B, _⟩
            have hpc1_eq : pc1A = pc1B := by omega
            subst hpc1_eq
            cases hbodyA : validateStmt prog.numSlots linkTable prog.body cur1A rest1A pc1A with
            | err => rw [hbodyA] at hsc'; simp at hsc'
            | ok cur2A rest2A pc2A =>
              rw [hbodyA] at hsc'; dsimp only at hsc'
              cases hbodyB : validateStmt prog.numSlots linkTable prog.body cur1B rest1B pc1A with
              | err => rw [hbodyB] at hpref; simp at hpref
              | ok cur2B rest2B pc2B =>
                rw [hbodyB] at hpref; dsimp only at hpref
                rcases validateStmt_unique_bytes prog.body cur1A cur2A cur1B cur2B rest1A rest2A rest1B rest2B pc1A pc2A pc2B
                    hm1A hm1B hbodyA hbodyB with ⟨hpc2_eq, bsBody, hbsBody_len, hbBodyA, hbBodyB⟩
                subst hpc2_eq
                have hm2A := validateStmt_cursor_mono prog.body cur1A cur2A rest1A rest2A pc1A pc2A hm1A hbodyA
                have hm2B := validateStmt_cursor_mono prog.body cur1B cur2B rest1B rest2B pc1A pc2A hm1B hbodyB
                cases hepiA : consumeBytesAt (epilogueBytes prog.retSlot prog.frameBytes) cur2A rest2A pc2A with
                | err => rw [hepiA] at hsc'; simp at hsc'
                | ok cur3A rest3A pc3A =>
                  rw [hepiA] at hsc'
                  rcases cursorMatches_consumeAt hm2A hepiA with ⟨hbEpiA, hm3A, hpc3A, hpc3A_lt⟩
                  rcases cursorMatches_consumeAt hm2B hpref with ⟨hbEpiB, hm3B, hpc3B, _⟩
                  have hpc3_eq : pc3A = pc3B := by omega
                  subst hpc3_eq
                  have hge2 : pc1A ≤ pc2A := by
                    have := validateStmt_pc_exact prog.numSlots linkTable prog.body cur1A cur2A rest1A rest2A pc1A pc2A hbodyA; omega
                  let fullBs := prologueBytes prog.frameBytes ++ (bsBody ++ epilogueBytes prog.retSlot prog.frameBytes)
                  have hfullA : hasBytesAt callerChunks.flatten 0 fullBs := by
                    apply hasBytesAt_append.mpr; refine ⟨hbProA, ?_⟩
                    rw [show 0 + (prologueBytes prog.frameBytes).length = pc1A by omega]
                    apply hasBytesAt_append.mpr; refine ⟨hbBodyA, ?_⟩
                    rw [hbsBody_len, Nat.add_sub_cancel' hge2]; exact hbEpiA
                  have hfullB : hasBytesAt linkedImageChunks.flatten 0 fullBs := by
                    apply hasBytesAt_append.mpr; refine ⟨hbProB, ?_⟩
                    rw [show 0 + (prologueBytes prog.frameBytes).length = pc1A by omega]
                    apply hasBytesAt_append.mpr; refine ⟨hbBodyB, ?_⟩
                    rw [hbsBody_len, Nat.add_sub_cancel' hge2]; exact hbEpiB
                  have hfull_len : fullBs.length = pc3A := by
                    simp only [fullBs, List.length_append, hbsBody_len, hpc3A, hpc1A]; omega
                  have hemptyA : cur3A ++ rest3A.flatten = [] := isEmptyChunks_sound cur3A rest3A hsc'
                  have hcaller_eq : callerChunks.flatten = fullBs := by
                    have hd := hfullA
                    unfold hasBytesAt at hd
                    rw [List.drop_zero, Nat.zero_add, hfull_len, hm3A.1, hemptyA, List.append_nil] at hd
                    exact hd
                  have hlinked_eq : linkedImageChunks.flatten = callerChunks.flatten ++ linkedImageChunks.flatten.drop pc3A := by
                    have hd := hfullB
                    unfold hasBytesAt at hd
                    rw [List.drop_zero, Nat.zero_add, hfull_len, ← hcaller_eq] at hd
                    exact hd
                  have hcaller_lt : callerChunks.flatten.length < 2 ^ 31 := by
                    rw [hcaller_eq, hfull_len]; exact hpc3A_lt
                  have hcallees_bytes := validateCalleesStream_sound callees cur3B rest3B pc3A hm3B hval
                  exact ⟨rfl, hwf, hcaller_lt, ⟨linkedImageChunks.flatten.drop pc3A, hlinked_eq⟩, hcallees_bytes⟩
      · exact Bool.noConfusion hsc'

/-- **Concrete Linked-Binary Reflective Soundness Theorem (`validateLinkedBinary_sound`)**:
Universally quantified over ALL adversarial post-call havoc schedules `havoc : Nat → CallerSavedHavoc`!
Given `validateLinkedBinary prog callees callerChunks linkedImageChunks = true` (discharged by `rfl`!),
`∀ lc ∈ callees, CalleeFramePreserving lc.contract`, `StackMemDisjoint`, and `ProgSafe`,
directly concludes full concrete linked-binary execution (`ExecLinkedBinary linkedImageChunks.flatten callees havoc`),
exact instruction budget (`steps ≤ stepBound`), memory frame preservation, ABI callee-saved preservation,
and exact `staticStackBound` — with ZERO bespoke per-function Lean and ZERO vacuous layout hypotheses! -/
theorem validateLinkedBinary_sound
    (prog : ScalarCallProg)
    (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateLinkedBinary prog callees callerChunks linkedImageChunks = true)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : staticStackBound prog (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hsafe : ProgSafe prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary linkedImageChunks.flatten callees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ stepBound prog linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ staticStackBound prog linkTable := by
  rcases validateLinkedBinary_implies_layout hval with ⟨hsc, hwf, hlayout⟩
  have hcaller := validateScalarCallProg_sound prog (callees.map LinkedCallee.toLinkEntry) callerChunks hsc
  exact compositional_call_link_sound prog callees callerChunks.flatten linkedImageChunks.flatten
    hwf hlayout hcaller hframes init writable stackLimit stackMem0 halign hstack hsafe

/-- **Inclusive Resource-Bounded Concrete Linked-Binary Soundness Theorem
(`validateLinkedBinary_inclusive_sound`)**:
Universally quantified over ALL arbitrary pre-existing stack memories `stackMem0 : Mem` and
ALL adversarial `havoc : Nat → CallerSavedHavoc`, proves BOTH:
- caller instruction budget `steps ≤ callerStepBound prog linkTable init`, AND
- **inclusive total step budget** `totalSteps ≤ inclusiveStepBound prog callees init`
  (charging every invoked callee's real execution fuel `fuel ≤ lc.contract.calleeStepBound ...`
  and verifying concrete callee peak stack `peakStack ≤ lc.contract.calleeStackBytes` via
  non-vacuous `lc.peakStackFn`)! -/
theorem validateLinkedBinary_inclusive_sound
    (prog : ScalarCallProg)
    (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (hval : validateLinkedBinary prog callees callerChunks linkedImageChunks = true)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : staticStackBound prog (callees.map LinkedCallee.toLinkEntry) ≤ stackLimit)
    (_hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hsafe : ProgSafe prog (callees.map LinkedCallee.toLinkEntry)
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecLinkedBinaryResource linkedImageChunks.flatten callees havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ callerStepBound prog linkTable init ∧
      totalSteps ≤ inclusiveStepBound prog callees init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ staticStackBound prog linkTable := by
  rcases validateLinkedBinary_implies_layout hval with ⟨hsc, hwf, hlayout⟩
  have hcaller := validateScalarCallProg_inclusive_sound prog (callees.map LinkedCallee.toLinkEntry) callerChunks hsc
  exact compositional_call_link_inclusive_sound prog callees callerChunks.flatten linkedImageChunks.flatten
    hwf hlayout hcaller hframes hres init writable stackLimit stackMem0 halign hstack hsafe

/-! ============================================================================
    SECTION 5C: Reflective Safety Checker (`checkProgSafe` + `checkProgSafe_sound`)
    ============================================================================ -/

/-- Abstract value tracked per stack slot during `checkProgSafe`. -/
inductive AbsVal where
  | top
  | constVal      (v : BitVec 64)
  | entryArg      (idx : Nat)
  | range         (lo hi : Nat)
  | ptrPlusConst  (baseArg : Nat) (off : Nat)
  | ptrPlusSlot   (baseArg : Nat) (offSlot : Nat)
  | tableIdx      (tblIdx : Nat)
  | tableByteOff  (tblIdx : Nat)
  | tableEntryPtr (tblIdx : Nat)
  | tableIndirLen (tblIdx : Nat) (entrySlot : Nat)
  deriving DecidableEq, Repr

/-- Relational and span-authorization facts tracked during `checkProgSafe`. -/
inductive AbsFact where
  | spanSlot       (ptrSlot lenSlot : Nat)
  | spanConst      (ptrSlot : Nat) (minBytes : Nat)
  | constLe        (c : Nat) (s : Nat)
  | slotLeConst    (s : Nat) (c : Nat)
  | slotLeSlot     (s1 s2 : Nat)
  | sumConstLeSlot (s1 c s2 : Nat)
  | sumSlotLeSlot  (s1 s2 s3 : Nat)
  | eqSlot         (s1 s2 : Nat)
  | eqSumConst     (dst s c : Nat)
  | eqDiff         (dst s1 s2 : Nat)
  deriving DecidableEq, Repr

/-- Abstract state for path-sensitive reflective safety verification. -/
structure AbsState where
  memClean   : Bool
  slots      : List (Nat × AbsVal)
  facts      : List AbsFact
  guardTrue  : List (Nat × List AbsFact)
  guardFalse : List (Nat × List AbsFact)
  deriving DecidableEq, Repr

def absValMentions (s : Nat) : AbsVal → Bool
  | .ptrPlusSlot _ offSlot => offSlot == s
  | .tableIndirLen _ entrySlot => entrySlot == s
  | _ => false

def absFactMentions (s : Nat) : AbsFact → Bool
  | .spanSlot p l => p == s || l == s
  | .spanConst p _ => p == s
  | .constLe _ k => k == s
  | .slotLeConst k _ => k == s
  | .slotLeSlot a b => a == s || b == s
  | .sumConstLeSlot a _ b => a == s || b == s
  | .sumSlotLeSlot a b c => a == s || b == s || c == s
  | .eqSlot a b => a == s || b == s
  | .eqSumConst d a _ => d == s || a == s
  | .eqDiff d a b => d == s || a == s || b == s

def addFactUnique (f : AbsFact) (fs : List AbsFact) : List AbsFact :=
  if fs.contains f then fs else f :: fs

def mergeFacts (src dst : List AbsFact) : List AbsFact :=
  src.foldl (fun acc f => addFactUnique f acc) dst

def getAbsSlot (st : AbsState) (s : Nat) : AbsVal :=
  match st.slots.find? (fun p => p.1 == s) with
  | some p => p.2
  | none => .top

def getGuardFacts (gs : List (Nat × List AbsFact)) (flag : Nat) : List AbsFact :=
  match gs.find? (fun p => p.1 == flag) with
  | some p => p.2
  | none => []

def setGuardFacts (gs : List (Nat × List AbsFact)) (flag : Nat) (fs : List AbsFact) :
    List (Nat × List AbsFact) :=
  let cleaned := gs.filter (fun p => p.1 != flag)
  if fs.isEmpty then cleaned else (flag, fs) :: cleaned

def invalidateSlot (st : AbsState) (dst : Nat) : AbsState :=
  { memClean := st.memClean,
    slots := st.slots.filter (fun p => p.1 != dst && !absValMentions dst p.2),
    facts := st.facts.filter (fun f => !absFactMentions dst f),
    guardTrue := (st.guardTrue.filter (fun p => p.1 != dst)).map
      (fun p => (p.1, p.2.filter (fun f => !absFactMentions dst f))),
    guardFalse := (st.guardFalse.filter (fun p => p.1 != dst)).map
      (fun p => (p.1, p.2.filter (fun f => !absFactMentions dst f))) }

def setAbsSlotVal (st : AbsState) (dst : Nat) (v : AbsVal) : AbsState :=
  let st1 := invalidateSlot st dst
  match v with
  | .top => st1
  | _ => { st1 with slots := (dst, v) :: st1.slots }

def addFacts (st : AbsState) (fs : List AbsFact) : AbsState :=
  { st with facts := mergeFacts fs st.facts }

def getConstNat (st : AbsState) (s : Nat) : Option Nat :=
  match getAbsSlot st s with
  | .constVal v => some v.toNat
  | _ => none

def getLowerBound (st : AbsState) (s : Nat) : Nat :=
  let fromSlot := match getAbsSlot st s with
    | .constVal v => v.toNat
    | .range lo _ => lo
    | _ => 0
  st.facts.foldl (fun acc f =>
    match f with
    | .constLe c k => if k == s then Nat.max acc c else acc
    | _ => acc) fromSlot

def optMinNat : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (Nat.min a b)

def getUpperBound (st : AbsState) (s : Nat) : Option Nat :=
  let fromSlot := match getAbsSlot st s with
    | .constVal v => some v.toNat
    | .range _ hi => some hi
    | _ => none
  st.facts.foldl (fun acc f =>
    match f with
    | .slotLeConst k c => if k == s then optMinNat acc (some c) else acc
    | _ => acc) fromSlot

def slotRangeFacts (slots : List (Nat × AbsVal)) : List AbsFact :=
  slots.foldl (fun acc p =>
    match p.2 with
    | .constVal v => addFactUnique (.constLe v.toNat p.1) (addFactUnique (.slotLeConst p.1 v.toNat) acc)
    | .range lo hi =>
      let acc1 := if lo == 0 then acc else addFactUnique (.constLe lo p.1) acc
      addFactUnique (.slotLeConst p.1 hi) acc1
    | _ => acc) []

/-- Check if `env ptrSlot` has an authorized span covering `[off, off + width)`. -/
def checkSpanConstCover (st : AbsState) (ptrSlot : Nat) (needBytes : Nat) : Bool :=
  st.facts.any fun f =>
    match f with
    | .spanConst p m => p == ptrSlot && needBytes ≤ m
    | .spanSlot p l => p == ptrSlot && needBytes ≤ getLowerBound st l
    | _ => false

def checkLoadSafe (pre : EntryExtentPre) (st : AbsState) (w : LoadWidth) (base idx : Nat) : Bool :=
  let bw := w.byteWidth
  let byIdxHi :=
    match getUpperBound st idx with
    | none => false
    | some idxHi =>
      let need := idxHi + bw
      if checkSpanConstCover st base need then true
      else
        match getAbsSlot st base with
        | .tableEntryPtr tblIdx =>
          match pre.readableTables[tblIdx]? with
          | some t => need ≤ 2 ^ t.strideShift
          | none => false
        | .ptrPlusConst bArg off =>
          st.slots.any fun p =>
            match p.2 with
            | .entryArg i => i == bArg && checkSpanConstCover st p.1 (off + need)
            | _ => false
        | _ => false
  if byIdxHi then true
  else
    -- Dynamic offset bounded relative to a slice length (`sumConstLeSlot idx c lenS` or `eqSumConst idx sBase cOff`)
    st.facts.any fun f =>
      match f with
      | .spanSlot p lenS =>
        if p == base then
          (st.facts.any fun g =>
            match g with
            | .sumConstLeSlot s1 c s2 => s1 == idx && s2 == lenS && bw ≤ c
            | _ => false) ||
          (st.facts.any fun g =>
            match g with
            | .eqSumConst d sBase cOff =>
              d == idx &&
              st.facts.any fun h =>
                match h with
                | .sumConstLeSlot s1 cLim s2 => s1 == sBase && s2 == lenS && cOff + bw ≤ cLim
                | _ => false
            | _ => false)
        else false
      | _ => false

def checkSliceArg (st : AbsState) (ptrSlot lenSlot maxLen : Nat) : Bool :=
  let lenOk := match getUpperBound st lenSlot with
    | some hi => hi ≤ maxLen
    | none => false
  if !lenOk then false
  else if st.facts.contains (.spanSlot ptrSlot lenSlot) then true
  else
    match getUpperBound st lenSlot with
    | some hi =>
      if checkSpanConstCover st ptrSlot hi then true
      else
        match getAbsSlot st ptrSlot with
        | .ptrPlusConst bArg off =>
          st.slots.any fun p =>
            match p.2 with
            | .entryArg i =>
              i == bArg &&
              st.facts.any fun f =>
                match f with
                | .spanSlot bp bl =>
                  bp == p.1 &&
                  ((off + hi ≤ getLowerBound st bl) ||
                   st.facts.any fun g =>
                     match g with
                     | .sumConstLeSlot s1 c s2 => s1 == lenSlot && s2 == bl && off ≤ c
                     | _ => false)
                | _ => false
            | _ => false
        | .ptrPlusSlot bArg offSlot =>
          st.slots.any fun p =>
            match p.2 with
            | .entryArg i =>
              i == bArg &&
              st.facts.any fun f =>
                match f with
                | .spanSlot bp bl =>
                  bp == p.1 && st.facts.contains (.sumSlotLeSlot offSlot lenSlot bl)
                | _ => false
            | _ => false
        | _ => false
    | none => false

def checkCallPre (pre : EntryExtentPre) (st : AbsState) (args : List Nat) (cpre : EntryExtentPre) : Bool :=
  (args.length ≤ 4) &&
  cpre.readableConst.all (fun p =>
    match args[p.1]? with
    | some s => p.2 < 2 ^ 62 && checkSpanConstCover st s p.2
    | none => false) &&
  cpre.writableConst.all (fun p =>
    match args[p.1]? with
    | some s =>
      match getAbsSlot st s with
      | .entryArg i => pre.writableConst.contains (i, p.2)
      | _ => false
    | none => false) &&
  cpre.readableSlices.all (fun s =>
    match args[s.1]?, args[s.2.1]? with
    | some pS, some lS => s.2.2 < 2 ^ 62 && checkSliceArg st pS lS s.2.2
    | _, _ => false) &&
  cpre.readableTables.isEmpty &&
  cpre.argBounds.all (fun b =>
    match args[b.1]? with
    | some s =>
      b.2.1 ≤ getLowerBound st s &&
      (match getUpperBound st s with | some hi => hi ≤ b.2.2 | none => false)
    | none => false)

/-- Join two `AbsState`s after `ifNz`, including path-sensitive `flag == 0` guard lifting! -/
def joinAbsState (stT stE : AbsState) : AbsState :=
  let clean := stT.memClean && stE.memClean
  let commonSlots := stT.slots.filter (fun p => getAbsSlot stE p.1 == p.2)
  let commonFacts := stT.facts.filter (fun f => stE.facts.contains f)
  let commonGuardsT := stT.guardTrue.map (fun p =>
    let fsE := getGuardFacts stE.guardTrue p.1
    (p.1, p.2.filter (fun f => fsE.contains f)))
  let zeroInT := stT.slots.filterMap (fun p =>
    if p.2 == .constVal 0#64 && getAbsSlot stE p.1 != .constVal 0#64 then some p.1 else none)
  let zeroInE := stE.slots.filterMap (fun p =>
    if p.2 == .constVal 0#64 && getAbsSlot stT p.1 != .constVal 0#64 then some p.1 else none)
  let liftedFromE :=
    let diffE := stE.slots.filter (fun p => getAbsSlot stT p.1 != p.2)
    let baseE := mergeFacts (slotRangeFacts diffE) stE.facts
    zeroInT.foldl (fun acc flag =>
      let fs := mergeFacts (getGuardFacts stE.guardTrue flag) baseE
      let prev := getGuardFacts acc flag
      setGuardFacts acc flag (mergeFacts fs prev)) commonGuardsT
  let liftedBoth :=
    let diffT := stT.slots.filter (fun p => getAbsSlot stE p.1 != p.2)
    let baseT := mergeFacts (slotRangeFacts diffT) stT.facts
    zeroInE.foldl (fun acc flag =>
      let fs := mergeFacts (getGuardFacts stT.guardTrue flag) baseT
      let prev := getGuardFacts acc flag
      setGuardFacts acc flag (mergeFacts fs prev)) liftedFromE
  let commonGuardsF := stT.guardFalse.map (fun p =>
    let fsE := getGuardFacts stE.guardFalse p.1
    (p.1, p.2.filter (fun f => fsE.contains f)))
  { memClean := clean,
    slots := commonSlots,
    facts := commonFacts,
    guardTrue := liftedBoth.filter (fun p => !p.2.isEmpty),
    guardFalse := commonGuardsF.filter (fun p => !p.2.isEmpty) }

/-- Abstract state subsumption: `absSubsumes stA stB = true` implies every concrete state
satisfying `stA` also satisfies `stB`. -/
def absSubsumes (stA stB : AbsState) : Bool :=
  (!stB.memClean || stA.memClean) &&
  stB.slots.all (fun p => getAbsSlot stA p.1 == p.2) &&
  stB.facts.all (fun f => stA.facts.contains f) &&
  stB.guardTrue.all (fun p =>
    let fsA := getGuardFacts stA.guardTrue p.1
    p.2.all (fun f => fsA.contains f)) &&
  stB.guardFalse.all (fun p =>
    let fsA := getGuardFacts stA.guardFalse p.1
    p.2.all (fun f => fsA.contains f))

/-- Widen `st` before checking a `forLoop`: preserve slots not written by `body`, preserve
`tableIdx` slots (for masked probe-index loops), and keep only facts/guards over unmodified slots. -/
def widenForLoop (st : AbsState) (iterSlot : Nat) (body : ScalarCallStmt) : AbsState :=
  let keepSlot (s : Nat) (v : AbsVal) : Bool :=
    if s == iterSlot then false
    else if slotNotWritten s body then
      match v with
      | .ptrPlusSlot _ offS => offS != iterSlot && slotNotWritten offS body
      | .tableIndirLen _ eS => eS != iterSlot && slotNotWritten eS body
      | _ => true
    else
      match v with
      | .tableIdx _ => true
      | _ => false
  let factUnmod (f : AbsFact) : Bool :=
    match f with
    | .spanSlot p l => p != iterSlot && l != iterSlot && slotNotWritten p body && slotNotWritten l body
    | .spanConst p _ => p != iterSlot && slotNotWritten p body
    | .constLe _ k => k != iterSlot && slotNotWritten k body
    | .slotLeConst k _ => k != iterSlot && slotNotWritten k body
    | .slotLeSlot a b => a != iterSlot && b != iterSlot && slotNotWritten a body && slotNotWritten b body
    | .sumConstLeSlot a _ b => a != iterSlot && b != iterSlot && slotNotWritten a body && slotNotWritten b body
    | .sumSlotLeSlot a b c =>
      a != iterSlot && b != iterSlot && c != iterSlot &&
      slotNotWritten a body && slotNotWritten b body && slotNotWritten c body
    | .eqSlot a b => a != iterSlot && b != iterSlot && slotNotWritten a body && slotNotWritten b body
    | .eqSumConst d a _ => d != iterSlot && a != iterSlot && slotNotWritten d body && slotNotWritten a body
    | .eqDiff d a b =>
      d != iterSlot && a != iterSlot && b != iterSlot &&
      slotNotWritten d body && slotNotWritten a body && slotNotWritten b body
  { memClean := st.memClean,
    slots := st.slots.filter (fun p => keepSlot p.1 p.2),
    facts := st.facts.filter factUnmod,
    guardTrue := [],
    guardFalse := [] }

/-- Derive relational facts from a `binOp` before invalidating `dst` (so `lhs == dst` works too!). -/
def evalBinOpAbs (pre : EntryExtentPre) (st : AbsState) (op : ScalarBinOp)
    (dst lhs rhs : Nat) : AbsState :=
  let lv := getAbsSlot st lhs
  let rv := getAbsSlot st rhs
  let lLo := getLowerBound st lhs
  let rLo := getLowerBound st rhs
  let lHi := getUpperBound st lhs
  let rHi := getUpperBound st rhs
  let lConst := getConstNat st lhs
  let rConst := getConstNat st rhs
  let newVal : AbsVal :=
    match op with
    | .add =>
      match lv, rv with
      | .entryArg bArg, .tableByteOff tblIdx =>
        match pre.readableTables[tblIdx]? with
        | some t => if t.baseArgIdx == bArg then .tableEntryPtr tblIdx else .top
        | none => .top
      | .entryArg bArg, _ =>
        match rConst with
        | some c => if c < 2 ^ 32 then .ptrPlusConst bArg c else .top
        | none => if rhs != dst then .ptrPlusSlot bArg rhs else .top
      | _, _ =>
        match lHi, rHi with
        | some a, some b => if a + b < 2 ^ 64 then .range (lLo + rLo) (a + b) else .top
        | _, _ => .top
    | .sub =>
      if st.facts.contains (.slotLeSlot rhs lhs) then
        match lHi with
        | some a => .range 0 a
        | none => .top
      else .top
    | .band =>
      match rv with
      | .entryArg mArg =>
        match pre.readableTables.findIdx? (fun t => t.maskArgIdx == mArg) with
        | some tblIdx => .tableIdx tblIdx
        | none =>
          match rHi with
          | some b => .range 0 b
          | none => .top
      | _ =>
        match lHi, rHi with
        | some a, some b => .range 0 (Nat.min a b)
        | some a, none => .range 0 a
        | none, some b => .range 0 b
        | none, none => .top
    | .bor =>
      match lHi, rHi with
      | some a, some b => if a + b < 2 ^ 64 then .range 0 (a + b) else .top
      | _, _ => .top
    | .shl =>
      match lv, rConst with
      | .tableIdx tblIdx, some sh =>
        match pre.readableTables[tblIdx]? with
        | some t => if t.strideShift == sh then .tableByteOff tblIdx else .top
        | none => .top
      | _, some sh =>
        if sh < 30 then
          match lHi with
          | some a => if a * 2 ^ sh < 2 ^ 64 then .range (lLo * 2 ^ sh) (a * 2 ^ sh) else .top
          | none => .top
        else .top
      | _, none => .top
    | .shr =>
      match rConst with
      | some sh =>
        if sh < 64 then
          match lHi with
          | some a => .range (lLo / 2 ^ sh) (a / 2 ^ sh)
          | none => .top
        else .top
      | none => .top
    | .eq | .ne | .ult | .ule | .slt | .sle => .range 0 1
    | _ => .top
  -- Compute extra relational facts (when `lhs != dst && rhs != dst`)
  let extraFacts : List AbsFact :=
    if lhs == dst || rhs == dst then []
    else
      match op with
      | .add =>
        match lConst, rConst, lHi, rHi with
        | some c, _, _, some b =>
          if c + b < 2 ^ 64 then [.eqSumConst dst rhs c] else []
        | _, some c, some a, _ =>
          if a + c < 2 ^ 64 then [.eqSumConst dst lhs c] else []
        | _, _, _, _ => []
      | .sub =>
        if st.facts.contains (.slotLeSlot rhs lhs) then
          let baseF := [.eqDiff dst lhs rhs]
          -- Transitive slice-sum deduction: `eqSumConst offS ihlS c` + `eqDiff dst totS ihlS` + `sumConstLeSlot totS c limS`
          -- implies `sumSlotLeSlot offS dst limS`!
          let derived := st.facts.foldl (fun acc f =>
            match f with
            | .eqSumConst offS sA c =>
              if sA == rhs && offS != dst then
                st.facts.foldl (fun acc2 g =>
                  match g with
                  | .sumConstLeSlot sT c2 limS =>
                    if sT == lhs && limS != dst && c ≤ c2 then
                      addFactUnique (.sumSlotLeSlot offS dst limS) acc2
                    else acc2
                  | _ => acc2) acc
              else acc
            | _ => acc) baseF
          derived
        else []
      | _ => []
  -- Guard facts for comparison / boolean OR operations
  let newGuardT : List AbsFact :=
    if lhs == dst || rhs == dst then []
    else
      match op with
      | .eq => [.eqSlot lhs rhs]
      | _ => []
  let newGuardF : List AbsFact :=
    match op with
    | .bor =>
      -- When `lhs | rhs == 0`, BOTH `lhs == 0` and `rhs == 0` (even if `lhs == dst` or `rhs == dst`!)
      let gfL := getGuardFacts st.guardFalse lhs
      let gfR := getGuardFacts st.guardFalse rhs
      (mergeFacts gfL gfR).filter (fun f => !absFactMentions dst f)
    | .ult =>
      if lhs == dst || rhs == dst then []
      else
        let base := [.slotLeSlot rhs lhs]
        let f1 := match rConst with | some c => addFactUnique (.constLe c lhs) base | none => base
        let f2 := match lConst with | some c => addFactUnique (.slotLeConst rhs c) f1 | none => f1
        -- Expand `eqSumConst rhs sA c`: `rhs ≤ lhs` implies `sA + c ≤ lhs` (and chains one step!)
        st.facts.foldl (fun acc f =>
          match f with
          | .eqSumConst d sA c =>
            if d == rhs && sA != dst then
              let acc1 := addFactUnique (.sumConstLeSlot sA c lhs) acc
              let acc2 := addFactUnique (.slotLeSlot sA lhs) acc1
              st.facts.foldl (fun acc3 g =>
                match g with
                | .eqSumConst d2 sB c2 =>
                  if d2 == sA && sB != dst then addFactUnique (.sumConstLeSlot sB (c2 + c) lhs) acc3
                  else acc3
                | _ => acc3) acc2
            else acc
          | _ => acc) f2
    | _ => []
  let st1 := setAbsSlotVal st dst newVal
  let st2 := addFacts st1 extraFacts
  let st3 := { st2 with
    guardTrue := setGuardFacts st2.guardTrue dst newGuardT,
    guardFalse := setGuardFacts st2.guardFalse dst newGuardF }
  st3

/-- Single-pass reflective safety checker for `ScalarCallStmt`. -/
def checkStmtSafe (pre : EntryExtentPre) (linkTable : List LinkEntry) :
    ScalarCallStmt → AbsState → Option AbsState
  | .nop, st => some st
  | .setConst dst imm, st => some (setAbsSlotVal st dst (.constVal imm))
  | .copy dst src, st =>
    let v0 := getAbsSlot st src
    let v := if absValMentions dst v0 then .top else v0
    let st1 := setAbsSlotVal st dst v
    let st2 := if dst != src then addFacts st1 [.eqSlot dst src] else st1
    some st2
  | .binOp op dst lhs rhs, st => some (evalBinOpAbs pre st op dst lhs rhs)
  | .load w dst base idx, st =>
    if checkLoadSafe pre st w base idx then
      let baseV := getAbsSlot st base
      let idxC := getConstNat st idx
      let widthVal : AbsVal := match w with
        | .u8 => .range 0 255
        | .u16 => .range 0 65535
        | .u32 => .range 0 4294967295
        | .u64 => .top
      -- Detect indirect table length or pointer load (e.g. KV lookup table entry!)
      let (newVal, extraFacts) : AbsVal × List AbsFact :=
        match w, baseV, idxC with
        | .u64, .tableEntryPtr tblIdx, some off =>
          if st.memClean then
            match pre.readableTables[tblIdx]? with
            | some t =>
              if t.indirLenOff == some off && base != dst then
                (.tableIndirLen tblIdx base, [])
              else if t.indirPtrOff == some off && base != dst then
                -- Find any slot holding `tableIndirLen tblIdx base`, and any slot equal to it with `< 2^62`!
                let fs := st.slots.foldl (fun acc p =>
                  match p.2 with
                  | .tableIndirLen t2 eS =>
                    if t2 == tblIdx && eS == base && p.1 != dst then
                      let acc1 := match getUpperBound st p.1 with
                        | some hi => if hi < 2 ^ 62 then addFactUnique (.spanSlot dst p.1) acc else acc
                        | none => acc
                      st.facts.foldl (fun acc2 f =>
                        match f with
                        | .eqSlot a b =>
                          let other := if a == p.1 then some b else if b == p.1 then some a else none
                          match other with
                          | some oS =>
                            if oS != dst then
                              match getUpperBound st oS with
                              | some hi => if hi < 2 ^ 62 then addFactUnique (.spanSlot dst oS) acc2 else acc2
                              | none => acc2
                            else acc2
                          | none => acc2
                        | _ => acc2) acc1
                    else acc
                  | _ => acc) []
                (.top, fs)
              else (.top, [])
            | none => (.top, [])
          else (.top, [])
        | _, _, _ => (widthVal, [])
      some (addFacts (setAbsSlotVal st dst newVal) extraFacts)
    else none
  | .call dst calleeIdx _ args, st =>
    match linkTable[calleeIdx]? with
    | none => none
    | some e =>
      match e.contract.entryPre with
      | none => none
      | some cpre =>
        if args.length == e.contract.arity && checkCallPre pre st args cpre then
          let st1 := setAbsSlotVal st dst .top
          if e.contract.readOnly then some st1
          else
            -- Non-read-only callee may mutate memory: clear `memClean` and `tableIndirLen`
            some { st1 with
              memClean := false,
              slots := st1.slots.filter (fun p => match p.2 with | .tableIndirLen _ _ => false | _ => true) }
        else none
  | .ifNz cond thenBody elseBody, st =>
    let stT0 := addFacts st (getGuardFacts st.guardTrue cond)
    let stE0 := addFacts (setAbsSlotVal st cond (.constVal 0#64)) (getGuardFacts st.guardFalse cond)
    match checkStmtSafe pre linkTable thenBody stT0 with
    | none => none
    | some stT1 =>
      match checkStmtSafe pre linkTable elseBody stE0 with
      | none => none
      | some stE1 => some (joinAbsState stT1 stE1)
  | .forLoop countSlot iterSlot body, st =>
    let cntOk := match getUpperBound st countSlot with
      | some hi => hi < 2 ^ 62
      | none => false
    if cntOk && countSlot != iterSlot && slotNotWritten countSlot body && slotNotWritten iterSlot body then
      let stInv := widenForLoop st iterSlot body
      match checkStmtSafe pre linkTable body stInv with
      | none => none
      | some stAfter =>
        if absSubsumes stAfter stInv then some stInv else none
    else none
  | .pair s1 s2, st =>
    match checkStmtSafe pre linkTable s1 st with
    | none => none
    | some st1 => checkStmtSafe pre linkTable s2 st1

/-- Construct the initial `AbsState` directly from `EntryExtentPre`. -/
def initAbsState (pre : EntryExtentPre) : AbsState :=
  let baseSlots : List (Nat × AbsVal) :=
    [(0, .entryArg 0), (1, .entryArg 1), (2, .entryArg 2), (3, .entryArg 3)]
  let f1 := pre.readableConst.foldl (fun acc p =>
    if p.1 < 4 then addFactUnique (.spanConst p.1 p.2) acc else acc) []
  let f2 := pre.readableSlices.foldl (fun acc s =>
    if s.1 < 4 && s.2.1 < 4 then
      addFactUnique (.spanSlot s.1 s.2.1) (addFactUnique (.slotLeConst s.2.1 s.2.2) acc)
    else acc) f1
  let f3 := pre.argBounds.foldl (fun acc b =>
    if b.1 < 4 then
      addFactUnique (.constLe b.2.1 b.1) (addFactUnique (.slotLeConst b.1 b.2.2) acc)
    else acc) f2
  { memClean := true, slots := baseSlots, facts := f3, guardTrue := [], guardFalse := [] }

/-- **Decidable Reflective Program Safety Checker (`checkProgSafe`)**:
Checks BOTH must-define (definite initialization of every read slot + `prog.retSlot` starting
from prologue-written `[0, 1, 2, 3]`) AND that every `load`, `call`, and `forLoop` inside `prog`
is memory-safe, extent-bounded, and satisfies all callee preconditions solely from `pre : EntryExtentPre`
(discharged by `rfl`!). -/
def checkProgSafe (prog : ScalarCallProg) (linkTable : List LinkEntry)
    (pre : EntryExtentPre) : Bool :=
  checkProgDefInit prog &&
  (checkStmtSafe pre linkTable prog.body (initAbsState pre)).isSome

/-! ### Soundness Proof for `checkProgSafe` (`checkProgSafe_sound`) -/

@[simp] def AbsValSat (pre : EntryExtentPre) (a0 a1 a2 a3 : BitVec 64)
    (mem : Mem) (env : SlotEnv) : AbsVal → BitVec 64 → Prop
  | .top, _ => True
  | .constVal c, v => v = c
  | .entryArg idx, v => v = argAt4 a0 a1 a2 a3 idx
  | .range lo hi, v => lo ≤ v.toNat ∧ v.toNat ≤ hi
  | .ptrPlusConst baseArg off, v => v = argAt4 a0 a1 a2 a3 baseArg + BitVec.ofNat 64 off
  | .ptrPlusSlot baseArg offSlot, v => v = argAt4 a0 a1 a2 a3 baseArg + env offSlot
  | .tableIdx tblIdx, v =>
    ∃ t, pre.readableTables[tblIdx]? = some t ∧ v.toNat ≤ (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat
  | .tableByteOff tblIdx, v =>
    ∃ t idx, pre.readableTables[tblIdx]? = some t ∧
      idx ≤ (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat ∧
      v = BitVec.ofNat 64 (idx * 2 ^ t.strideShift)
  | .tableEntryPtr tblIdx, v =>
    ∃ t idx, pre.readableTables[tblIdx]? = some t ∧
      idx ≤ (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat ∧
      v = argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idx * 2 ^ t.strideShift)
  | .tableIndirLen tblIdx entrySlot, v =>
    ∃ t lOff, pre.readableTables[tblIdx]? = some t ∧
      t.indirLenOff = some lOff ∧
      v = readU64 mem (env entrySlot + BitVec.ofNat 64 lOff)

@[simp] def AbsFactSat (readable : List MemRange) (env : SlotEnv) : AbsFact → Prop
  | .spanSlot p l => spanInRanges (env p) (env l) readable
  | .spanConst p m => m < 2 ^ 62 ∧ spanInRanges (env p) (BitVec.ofNat 64 m) readable
  | .constLe c s => c ≤ (env s).toNat
  | .slotLeConst s c => (env s).toNat ≤ c
  | .slotLeSlot s1 s2 => (env s1).toNat ≤ (env s2).toNat
  | .sumConstLeSlot s1 c s2 => (env s1).toNat + c ≤ (env s2).toNat
  | .sumSlotLeSlot s1 s2 s3 => (env s1).toNat + (env s2).toNat ≤ (env s3).toNat
  | .eqSlot s1 s2 => env s1 = env s2
  | .eqSumConst dst s c => (env dst).toNat = (env s).toNat + c
  | .eqDiff dst s1 s2 => (env s2).toNat ≤ (env s1).toNat ∧ (env dst).toNat = (env s1).toNat - (env s2).toNat

structure AbsStateSat (pre : EntryExtentPre) (a0 a1 a2 a3 : BitVec 64)
    (initMem : Mem) (readable : List MemRange) (env : SlotEnv) (mem : Mem) (st : AbsState) : Prop where
  memClean_ok   : st.memClean = true → mem = initMem
  slots_ok      : ∀ p ∈ st.slots, AbsValSat pre a0 a1 a2 a3 mem env p.2 (env p.1)
  facts_ok      : ∀ f ∈ st.facts, AbsFactSat readable env f
  guardTrue_ok  : ∀ g ∈ st.guardTrue, env g.1 ≠ 0#64 → ∀ f ∈ g.2, AbsFactSat readable env f
  guardFalse_ok : ∀ g ∈ st.guardFalse, env g.1 = 0#64 → ∀ f ∈ g.2, AbsFactSat readable env f

private theorem absValSat_update_unmentioned {pre a0 a1 a2 a3 mem env dst nv av v}
    (hnot : absValMentions dst av = false)
    (h : AbsValSat pre a0 a1 a2 a3 mem env av v) :
    AbsValSat pre a0 a1 a2 a3 mem (updateSlot env dst nv) av v := by
  cases av with
  | top | constVal _ | entryArg _ | range _ _ | ptrPlusConst _ _ | tableIdx _ | tableByteOff _ | tableEntryPtr _ =>
    exact h
  | ptrPlusSlot bArg offS =>
    simp only [absValMentions, beq_eq_false_iff_ne] at hnot
    simpa [AbsValSat, updateSlot, beq_false_of_ne hnot] using h
  | tableIndirLen tIdx eS =>
    simp only [absValMentions, beq_eq_false_iff_ne] at hnot
    simpa [AbsValSat, updateSlot, beq_false_of_ne hnot] using h

private theorem absFactSat_update_unmentioned {readable env dst nv f}
    (hnot : absFactMentions dst f = false)
    (h : AbsFactSat readable env f) :
    AbsFactSat readable (updateSlot env dst nv) f := by
  cases f with
  | spanSlot p l =>
    simp only [absFactMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    simpa [AbsFactSat, updateSlot, beq_false_of_ne hnot.1, beq_false_of_ne hnot.2] using h
  | spanConst p m =>
    simp only [absFactMentions, beq_eq_false_iff_ne] at hnot
    simpa [AbsFactSat, updateSlot, beq_false_of_ne hnot] using h
  | constLe c s =>
    simp only [absFactMentions, beq_eq_false_iff_ne] at hnot
    simpa [AbsFactSat, updateSlot, beq_false_of_ne hnot] using h
  | slotLeConst s c =>
    simp only [absFactMentions, beq_eq_false_iff_ne] at hnot
    simpa [AbsFactSat, updateSlot, beq_false_of_ne hnot] using h
  | slotLeSlot a b =>
    simp only [absFactMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    simpa [AbsFactSat, updateSlot, beq_false_of_ne hnot.1, beq_false_of_ne hnot.2] using h
  | sumConstLeSlot a c b =>
    simp only [absFactMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    simpa [AbsFactSat, updateSlot, beq_false_of_ne hnot.1, beq_false_of_ne hnot.2] using h
  | sumSlotLeSlot a b c =>
    simp only [absFactMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    simpa [AbsFactSat, updateSlot, beq_false_of_ne hnot.1.1, beq_false_of_ne hnot.1.2, beq_false_of_ne hnot.2] using h
  | eqSlot a b =>
    simp only [absFactMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    simpa [AbsFactSat, updateSlot, beq_false_of_ne hnot.1, beq_false_of_ne hnot.2] using h
  | eqSumConst d a c =>
    simp only [absFactMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    simpa [AbsFactSat, updateSlot, beq_false_of_ne hnot.1, beq_false_of_ne hnot.2] using h
  | eqDiff d a b =>
    simp only [absFactMentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnot
    simpa [AbsFactSat, updateSlot, beq_false_of_ne hnot.1.1, beq_false_of_ne hnot.1.2, beq_false_of_ne hnot.2] using h

private theorem addFactUnique_mem {f x : AbsFact} {fs : List AbsFact}
    (h : x ∈ addFactUnique f fs) : x = f ∨ x ∈ fs := by
  unfold addFactUnique at h
  split at h
  · exact Or.inr h
  · exact List.mem_cons.mp h

private theorem mergeFacts_mem {src dst : List AbsFact} {x : AbsFact}
    (h : x ∈ mergeFacts src dst) : x ∈ src ∨ x ∈ dst := by
  unfold mergeFacts at h
  induction src generalizing dst with
  | nil => exact Or.inr h
  | cons f fs ih =>
    simp only [List.foldl_cons] at h
    rcases ih h with hfs | hadd
    · exact Or.inl (List.mem_cons_of_mem _ hfs)
    · rcases addFactUnique_mem hadd with rfl | hdst
      · exact Or.inl (List.mem_cons_self ..)
      · exact Or.inr hdst

private theorem getAbsSlot_sat {pre a0 a1 a2 a3 initMem readable env mem st}
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st) (s : Nat) :
    AbsValSat pre a0 a1 a2 a3 mem env (getAbsSlot st s) (env s) := by
  unfold getAbsSlot
  cases hf : st.slots.find? (fun p => p.1 == s) with
  | none => trivial
  | some p =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have heq : p.1 = s := eq_of_beq hpred
    rw [← heq]
    exact hs.slots_ok p hmem

private theorem getGuardFacts_mem {gs : List (Nat × List AbsFact)} {flag : Nat} {f : AbsFact}
    (hf : f ∈ getGuardFacts gs flag) : ∃ g ∈ gs, g.1 = flag ∧ f ∈ g.2 := by
  unfold getGuardFacts at hf
  cases hfind : gs.find? (fun p => p.1 == flag) with
  | none => rw [hfind] at hf; simp at hf
  | some p =>
    rw [hfind] at hf
    have hpred := List.find?_some hfind
    exact ⟨p, List.mem_of_find?_eq_some hfind, eq_of_beq hpred, hf⟩

private theorem getGuardTrue_sat {pre a0 a1 a2 a3 initMem readable env mem st flag f}
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st)
    (hnz : env flag ≠ 0#64) (hf : f ∈ getGuardFacts st.guardTrue flag) :
    AbsFactSat readable env f := by
  rcases getGuardFacts_mem hf with ⟨g, hg, hge, hfg⟩
  rw [← hge] at hnz
  exact hs.guardTrue_ok g hg hnz f hfg

private theorem getGuardFalse_sat {pre a0 a1 a2 a3 initMem readable env mem st flag f}
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st)
    (hz : env flag = 0#64) (hf : f ∈ getGuardFacts st.guardFalse flag) :
    AbsFactSat readable env f := by
  rcases getGuardFacts_mem hf with ⟨g, hg, hge, hfg⟩
  rw [← hge] at hz
  exact hs.guardFalse_ok g hg hz f hfg

private theorem setGuardFacts_mem {gs : List (Nat × List AbsFact)} {flag : Nat} {fs : List AbsFact}
    {g : Nat × List AbsFact} (hg : g ∈ setGuardFacts gs flag fs) :
    (g.1 = flag ∧ g.2 = fs) ∨ (g ∈ gs ∧ g.1 ≠ flag) := by
  unfold setGuardFacts at hg
  dsimp only at hg
  split at hg
  · right
    rcases List.mem_filter.mp hg with ⟨hm, hne⟩
    exact ⟨hm, bne_iff_ne.mp hne⟩
  · rcases List.mem_cons.mp hg with rfl | hrest
    · exact Or.inl ⟨rfl, rfl⟩
    · right
      rcases List.mem_filter.mp hrest with ⟨hm, hne⟩
      exact ⟨hm, bne_iff_ne.mp hne⟩

private theorem invalidateSlot_sat {pre a0 a1 a2 a3 initMem readable env mem st dst nv}
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st) :
    AbsStateSat pre a0 a1 a2 a3 initMem readable (updateSlot env dst nv) mem (invalidateSlot st dst) := by
  refine ⟨hs.memClean_ok, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_filter.mp hp with ⟨hpm, hcond⟩
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨hne, hnot⟩
    have hval := hs.slots_ok p hpm
    have hupd : updateSlot env dst nv p.1 = env p.1 := by simp [updateSlot, beq_false_of_ne hne]
    rw [hupd]
    exact absValSat_update_unmentioned hnot hval
  · intro f hf
    rcases List.mem_filter.mp hf with ⟨hfm, hnot⟩
    simp only [Bool.not_eq_true'] at hnot
    exact absFactSat_update_unmentioned hnot (hs.facts_ok f hfm)
  · intro g hg hnz f hf
    rcases List.mem_map.mp hg with ⟨p, hpm, rfl⟩
    rcases List.mem_filter.mp hpm with ⟨hp, hne⟩
    simp only [bne_iff_ne] at hne
    rcases List.mem_filter.mp hf with ⟨hfm, hnot⟩
    simp only [Bool.not_eq_true'] at hnot
    have hnz' : env p.1 ≠ 0#64 := by simpa [updateSlot, beq_false_of_ne hne] using hnz
    exact absFactSat_update_unmentioned hnot (hs.guardTrue_ok p hp hnz' f hfm)
  · intro g hg hz f hf
    rcases List.mem_map.mp hg with ⟨p, hpm, rfl⟩
    rcases List.mem_filter.mp hpm with ⟨hp, hne⟩
    simp only [bne_iff_ne] at hne
    rcases List.mem_filter.mp hf with ⟨hfm, hnot⟩
    simp only [Bool.not_eq_true'] at hnot
    have hz' : env p.1 = 0#64 := by simpa [updateSlot, beq_false_of_ne hne] using hz
    exact absFactSat_update_unmentioned hnot (hs.guardFalse_ok p hp hz' f hfm)

private theorem setAbsSlotVal_sat {pre a0 a1 a2 a3 initMem readable env mem st dst nv av}
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st)
    (hav : AbsValSat pre a0 a1 a2 a3 mem (updateSlot env dst nv) av nv) :
    AbsStateSat pre a0 a1 a2 a3 initMem readable (updateSlot env dst nv) mem (setAbsSlotVal st dst av) := by
  have hinv := invalidateSlot_sat (dst := dst) (nv := nv) hs
  unfold setAbsSlotVal
  cases av with
  | top => exact hinv
  | _ =>
    refine ⟨hinv.memClean_ok, ?_, hinv.facts_ok, hinv.guardTrue_ok, hinv.guardFalse_ok⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · simpa [updateSlot] using hav
    · exact hinv.slots_ok p hrest

private theorem addFacts_sat {pre a0 a1 a2 a3 initMem readable env mem st fs}
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st)
    (hfs : ∀ f ∈ fs, AbsFactSat readable env f) :
    AbsStateSat pre a0 a1 a2 a3 initMem readable env mem (addFacts st fs) := by
  refine ⟨hs.memClean_ok, hs.slots_ok, ?_, hs.guardTrue_ok, hs.guardFalse_ok⟩
  intro f hf
  rcases mergeFacts_mem hf with h1 | h2
  · exact hfs f h1
  · exact hs.facts_ok f h2

private theorem bv64_ofNat_toNat_eq (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by simp)

private theorem getConstNat_sat {pre a0 a1 a2 a3 initMem readable env mem st s c}
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st)
    (hc : getConstNat st s = some c) :
    (env s).toNat = c ∧ env s = BitVec.ofNat 64 c := by
  unfold getConstNat at hc
  cases hg : getAbsSlot st s with
  | constVal v =>
    rw [hg] at hc; injection hc with heq
    have hsat := getAbsSlot_sat hs s
    rw [hg] at hsat; simp only [AbsValSat] at hsat
    subst heq
    exact ⟨by rw [hsat], by rw [hsat, bv64_ofNat_toNat_eq]⟩
  | _ => rw [hg] at hc; cases hc

private theorem getLowerBound_sat {pre a0 a1 a2 a3 initMem readable env mem st s}
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st) :
    getLowerBound st s ≤ (env s).toNat := by
  unfold getLowerBound
  have hbase : (match getAbsSlot st s with
      | .constVal v => v.toNat
      | .range lo _ => lo
      | _ => 0) ≤ (env s).toNat := by
    have hsat := getAbsSlot_sat hs s
    cases hg : getAbsSlot st s with
    | constVal v => rw [hg] at hsat; simp only [AbsValSat] at hsat; simp [hsat]
    | range lo hi => rw [hg] at hsat; exact hsat.1
    | _ => exact Nat.zero_le _
  have aux : ∀ (fs : List AbsFact) (acc : Nat),
      acc ≤ (env s).toNat →
      (∀ f ∈ fs, AbsFactSat readable env f) →
      fs.foldl (fun a f => match f with | .constLe c k => if k == s then Nat.max a c else a | _ => a) acc ≤ (env s).toNat := by
    intro fs
    induction fs with
    | nil => intro acc ha _; exact ha
    | cons f rest ih =>
      intro acc ha hfs
      simp only [List.foldl_cons]
      apply ih
      · cases f with
        | constLe c k =>
          by_cases hk : k = s
          · subst hk
            have hf := hfs (.constLe c k) (List.mem_cons_self ..)
            simp only [beq_self_eq_true, ↓reduceIte]
            exact Nat.max_le.mpr ⟨ha, hf⟩
          · simp [beq_false_of_ne hk, ha]
        | _ => exact ha
      · intro f' hf'; exact hfs f' (List.mem_cons_of_mem _ hf')
  exact aux st.facts _ hbase hs.facts_ok

private theorem getUpperBound_sat {pre a0 a1 a2 a3 initMem readable env mem st s hi}
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st)
    (h : getUpperBound st s = some hi) :
    (env s).toNat ≤ hi := by
  unfold getUpperBound at h
  have hbase : ∀ u, (match getAbsSlot st s with
      | .constVal v => some v.toNat
      | .range _ h' => some h'
      | _ => none) = some u → (env s).toNat ≤ u := by
    intro u hu
    have hsat := getAbsSlot_sat hs s
    cases hg : getAbsSlot st s with
    | constVal v => rw [hg] at hu hsat; simp only [AbsValSat] at hsat; injection hu with heq; subst heq; simp [hsat]
    | range lo hi' => rw [hg] at hu hsat; injection hu with heq; subst heq; exact hsat.2
    | _ => rw [hg] at hu; cases hu
  have aux : ∀ (fs : List AbsFact) (acc : Option Nat),
      (∀ u, acc = some u → (env s).toNat ≤ u) →
      (∀ f ∈ fs, AbsFactSat readable env f) →
      ∀ u, fs.foldl (fun a f => match f with | .slotLeConst k c => if k == s then optMinNat a (some c) else a | _ => a) acc = some u →
      (env s).toNat ≤ u := by
    intro fs
    induction fs with
    | nil => intro acc ha _ u hu; exact ha u hu
    | cons f rest ih =>
      intro acc ha hfs u hu
      simp only [List.foldl_cons] at hu
      apply ih _ _ (fun f' hf' => hfs f' (List.mem_cons_of_mem _ hf')) u hu
      intro u' hu'
      cases f with
      | slotLeConst k c =>
        by_cases hk : k = s
        · subst hk
          have hf := hfs (.slotLeConst k c) (List.mem_cons_self ..)
          simp only [beq_self_eq_true, ↓reduceIte] at hu'
          cases acc with
          | none => simp only [optMinNat, Option.some.injEq] at hu'; subst hu'; exact hf
          | some a =>
            simp only [optMinNat, Option.some.injEq] at hu'; subst hu'
            exact Nat.le_min.mpr ⟨ha a rfl, hf⟩
        · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte] at hu'; exact ha u' hu'
      | _ => exact ha u' hu'
  exact aux st.facts _ hbase hs.facts_ok hi h

private theorem slotRangeFacts_sat_of {pre a0 a1 a2 a3 readable env mem ps f}
    (hps : ∀ p ∈ ps, AbsValSat pre a0 a1 a2 a3 mem env p.2 (env p.1))
    (hf : f ∈ slotRangeFacts ps) :
    AbsFactSat readable env f := by
  unfold slotRangeFacts at hf
  have aux : ∀ (ps : List (Nat × AbsVal)) (acc : List AbsFact),
      (∀ p ∈ ps, AbsValSat pre a0 a1 a2 a3 mem env p.2 (env p.1)) →
      (∀ x ∈ acc, AbsFactSat readable env x) →
      ∀ x ∈ ps.foldl (fun acc p =>
        match p.2 with
        | .constVal v => addFactUnique (.constLe v.toNat p.1) (addFactUnique (.slotLeConst p.1 v.toNat) acc)
        | .range lo hi =>
          let acc1 := if lo == 0 then acc else addFactUnique (.constLe lo p.1) acc
          addFactUnique (.slotLeConst p.1 hi) acc1
        | _ => acc) acc,
      AbsFactSat readable env x := by
    intro ps
    induction ps with
    | nil => intro acc _ hacc x hx; exact hacc x hx
    | cons p rest ih =>
      intro acc hps hacc x hx
      simp only [List.foldl_cons] at hx
      have hp := hps p (List.mem_cons_self ..)
      apply ih _ (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _ x hx
      intro y hy
      cases hv : p.2 with
      | constVal v =>
        rw [hv] at hy hp; simp only [AbsValSat] at hp
        rcases addFactUnique_mem hy with rfl | hy2
        · simp [AbsFactSat, hp]
        · rcases addFactUnique_mem hy2 with rfl | hy3
          · simp [AbsFactSat, hp]
          · exact hacc y hy3
      | range lo hi =>
        rw [hv] at hy hp
        simp only [AbsValSat] at hp
        rcases addFactUnique_mem hy with rfl | hy2
        · exact hp.2
        · split at hy2
          · exact hacc y hy2
          · rcases addFactUnique_mem hy2 with rfl | hy3
            · exact hp.1
            · exact hacc y hy3
      | _ => rw [hv] at hy; exact hacc y hy
  exact aux ps [] hps (fun _ h => by cases h) f hf

private theorem slotRangeFacts_sat {pre a0 a1 a2 a3 initMem readable env mem st f}
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st)
    (hf : f ∈ slotRangeFacts st.slots) :
    AbsFactSat readable env f :=
  slotRangeFacts_sat_of hs.slots_ok hf

private theorem checkSpanConstCover_sat {pre a0 a1 a2 a3 initMem readable env mem st p need}
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st)
    (h : checkSpanConstCover st p need = true) (hneed_lt : need < 2 ^ 64) :
    spanInRanges (env p) (BitVec.ofNat 64 need) readable := by
  unfold checkSpanConstCover at h
  rcases List.any_eq_true.mp h with ⟨f, hfm, hcond⟩
  have hfs := hs.facts_ok f hfm
  cases f with
  | spanConst ptr m =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨rfl, hle⟩
    rcases hfs with ⟨hm_lt, hspan⟩
    have hslice := spanInRanges_slice (off := 0) (subLen := BitVec.ofNat 64 need) hspan (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hneed_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega)
    simpa [BitVec.add_zero] using hslice
  | spanSlot ptr l =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
    rcases hcond with ⟨rfl, hle⟩
    have hlo := getLowerBound_sat (s := l) hs
    have hslice := spanInRanges_slice (off := 0) (subLen := BitVec.ofNat 64 need) hfs (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hneed_lt]; omega)
    simpa [BitVec.add_zero] using hslice
  | _ => simp at hcond

private theorem bv64_land_le_right (a b : BitVec 64) : (a &&& b).toNat ≤ b.toNat := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_right

private theorem bv64_land_le_left (a b : BitVec 64) : (a &&& b).toNat ≤ a.toNat := by
  rw [BitVec.toNat_and]
  exact Nat.and_le_left

private theorem bv_lor_le_add : ∀ {n : Nat} (a b : BitVec n), (a ||| b).toNat ≤ a.toNat + b.toNat
  | 0, a, b => by
    have ha := a.isLt; have hb := b.isLt; have ho := (a ||| b).isLt; omega
  | n + 1, a, b => by
    have h1 := bv_lor_le_add (a.truncate n) (b.truncate n)
    have hsplit : ∀ (x : BitVec (n + 1)),
        x.toNat = (if x.msb then 2 ^ n else 0) + (x.truncate n).toNat := by
      intro x
      have hx_lt := x.isLt
      have htr : (x.truncate n).toNat = x.toNat % 2 ^ n := by simp [BitVec.truncate]
      have hmsb : x.msb = decide (2 ^ n ≤ x.toNat) := by
        rw [BitVec.msb_eq_decide]; simp
      rw [htr, hmsb]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      by_cases hge : 2 ^ n ≤ x.toNat
      · simp only [decide_eq_true hge, ↓reduceIte]
        have hmod : x.toNat % 2 ^ n = x.toNat - 2 ^ n := by
          have : x.toNat = 2 ^ n + (x.toNat - 2 ^ n) := by omega
          conv => lhs; rw [this]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · simp only [decide_eq_false hge, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact (Nat.mod_eq_of_lt (by omega)).symm
    have htr_or : ((a ||| b).truncate n) = (a.truncate n ||| b.truncate n) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.truncate, hi]
    have hmsb_or : (a ||| b).msb = (a.msb || b.msb) := BitVec.msb_or
    rw [hsplit (a ||| b), hsplit a, hsplit b, htr_or, hmsb_or]
    cases a.msb <;> cases b.msb <;>
      simp only [Bool.or_true, Bool.or_false, ↓reduceIte, Bool.false_eq_true, Nat.zero_add] <;>
      omega

private theorem bv64_lor_le_add (a b : BitVec 64) : (a ||| b).toNat ≤ a.toNat + b.toNat :=
  bv_lor_le_add a b

private theorem bv64_or_eq_zero_iff (a b : BitVec 64) :
    (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
      rw [BitVec.getLsbD_zero]; exact this.1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at this
      rw [BitVec.getLsbD_zero]; exact this.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bv64_shl_toNat (a : BitVec 64) (k : Nat) (hno : a.toNat * 2 ^ k < 2 ^ 64) :
    (a <<< k).toNat = a.toNat * 2 ^ k := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hno]

private theorem bv64_shr_toNat (a : BitVec 64) (k : Nat) :
    (a >>> k).toNat = a.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem checkLoadSafe_sat {pre a0 a1 a2 a3 initMem readable writable env mem st w base idx}
    (hpre : EntryPreSatRaw pre a0 a1 a2 a3 initMem readable writable)
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st)
    (h : checkLoadSafe pre st w base idx = true) :
    inAnyRangeSpanB (env base + env idx) w.byteWidth readable = true := by
  have hbw_pos : 0 < w.byteWidth := by cases w <;> decide
  have hbw_le8 : w.byteWidth ≤ 8 := by cases w <;> decide
  have hidx_eq : env idx = BitVec.ofNat 64 (env idx).toNat := (bv64_ofNat_toNat_eq _).symm
  unfold checkLoadSafe at h
  by_cases hby : (match getUpperBound st idx with
      | none => false
      | some idxHi =>
        let need := idxHi + w.byteWidth
        if checkSpanConstCover st base need then true
        else
          match getAbsSlot st base with
          | .tableEntryPtr tblIdx =>
            match pre.readableTables[tblIdx]? with
            | some t => need ≤ 2 ^ t.strideShift
            | none => false
          | .ptrPlusConst bArg off =>
            st.slots.any fun p =>
              match p.2 with
              | .entryArg i => i == bArg && checkSpanConstCover st p.1 (off + need)
              | _ => false
          | _ => false) = true
  · cases hub : getUpperBound st idx with
    | none => rw [hub] at hby; simp at hby
    | some idxHi =>
      rw [hub] at hby
      have hidx_le : (env idx).toNat ≤ idxHi := getUpperBound_sat hs hub
      by_cases hcov : checkSpanConstCover st base (idxHi + w.byteWidth) = true
      · by_cases hneed_lt : idxHi + w.byteWidth < 2 ^ 64
        · have hspan := checkSpanConstCover_sat hs hcov hneed_lt
          rw [hidx_eq]
          exact spanInRanges_subspan hspan (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hneed_lt]; omega) hbw_pos (by omega)
        · unfold checkSpanConstCover at hcov
          rcases List.any_eq_true.mp hcov with ⟨f, hfm, hfc⟩
          have hfs := hs.facts_ok f hfm
          cases f with
          | spanConst ptr m =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfc
            rcases hfc with ⟨rfl, hle⟩; simp only [AbsFactSat] at hfs; omega
          | spanSlot ptr l =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfc
            rcases hfc with ⟨rfl, hle⟩
            have hlo := getLowerBound_sat (s := l) hs
            have hl_lt := (env l).isLt
            omega
          | _ => simp at hfc
      · simp only [hcov, Bool.false_eq_true, ↓reduceIte] at hby
        cases hb : getAbsSlot st base with
        | tableEntryPtr tblIdx =>
          rw [hb] at hby; dsimp only at hby
          cases ht : pre.readableTables[tblIdx]? with
          | none => rw [ht] at hby; simp at hby
          | some t =>
            rw [ht] at hby; simp only [decide_eq_true_eq] at hby
            have hbv := getAbsSlot_sat hs base; rw [hb] at hbv
            rcases hbv with ⟨t', idxV, ht', hidxV_le, hbase_eq⟩
            rw [ht] at ht'; injection ht' with hteq; subst hteq
            have htsat := hpre.2.2.2.1 t (List.mem_of_getElem? ht)
            rcases htsat with ⟨hsh_lt, hmask_le, htot_lt, hspanT, _⟩
            have hprod_le : (idxV + 1) * 2 ^ t.strideShift ≤ ((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift :=
              Nat.mul_le_mul_right _ (Nat.succ_le_succ hidxV_le)
            have htot_le : ((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift ≤ (t.maxMask + 1) * 2 ^ t.strideShift :=
              Nat.mul_le_mul_right _ (Nat.succ_le_succ hmask_le)
            have haddr : env base + env idx = argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idxV * 2 ^ t.strideShift + (env idx).toNat) := by
              calc env base + env idx
                _ = (argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idxV * 2 ^ t.strideShift)) + BitVec.ofNat 64 (env idx).toNat := by
                    rw [hbase_eq]; congr 1
                _ = argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idxV * 2 ^ t.strideShift + (env idx).toNat) := by
                    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
            rw [haddr]
            exact spanInRanges_subspan hspanT (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              have : idxV * 2 ^ t.strideShift + 2 ^ t.strideShift = (idxV + 1) * 2 ^ t.strideShift := by
                rw [Nat.add_mul, Nat.one_mul]
              omega) hbw_pos (by omega)
        | ptrPlusConst bArg off =>
          rw [hb] at hby; dsimp only at hby
          rcases List.any_eq_true.mp hby with ⟨p, hpm, hpc⟩
          have hbv := getAbsSlot_sat hs base; rw [hb] at hbv; simp only [AbsValSat] at hbv
          have hpv := hs.slots_ok p hpm
          cases hp2 : p.2 with
          | entryArg i =>
            rw [hp2] at hpc hpv; simp only [AbsValSat] at hpv
            simp only [Bool.and_eq_true, beq_iff_eq] at hpc
            rcases hpc with ⟨rfl, hcov2⟩
            by_cases hneed_lt : off + (idxHi + w.byteWidth) < 2 ^ 64
            · have hspan := checkSpanConstCover_sat hs hcov2 hneed_lt
              have haddr : env base + env idx = env p.1 + BitVec.ofNat 64 (off + (env idx).toNat) := by
                calc env base + env idx
                  _ = (env p.1 + BitVec.ofNat 64 off) + BitVec.ofNat 64 (env idx).toNat := by
                      rw [hbv, ← hpv]; congr 1
                  _ = env p.1 + BitVec.ofNat 64 (off + (env idx).toNat) := by
                      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              rw [haddr]
              exact spanInRanges_subspan hspan (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hneed_lt]; omega) hbw_pos (by omega)
            · unfold checkSpanConstCover at hcov2
              rcases List.any_eq_true.mp hcov2 with ⟨f, hfm, hfc⟩
              have hfs := hs.facts_ok f hfm
              cases f with
              | spanConst ptr m =>
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfc; simp only [AbsFactSat] at hfs; omega
              | spanSlot ptr l =>
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfc
                rcases hfc with ⟨rfl, hle⟩
                have hlo := getLowerBound_sat (s := l) hs; have := (env l).isLt; omega
              | _ => simp at hfc
          | _ => rw [hp2] at hpc; simp at hpc
        | _ => rw [hb] at hby; simp at hby
  · simp only [hby, Bool.false_eq_true, ↓reduceIte] at h
    rcases List.any_eq_true.mp h with ⟨f, hfm, hfc⟩
    have hfs := hs.facts_ok f hfm
    cases f with
    | spanSlot p lenS =>
      simp only [AbsFactSat] at hfs
      dsimp only at hfc
      split at hfc
      · rename_i hp_eq
        simp only [beq_iff_eq] at hp_eq; subst hp_eq
        rcases Bool.or_eq_true _ _ |>.mp hfc with h1 | h2
        · rcases List.any_eq_true.mp h1 with ⟨g, hgm, hgc⟩
          have hgs := hs.facts_ok g hgm
          cases g with
          | sumConstLeSlot s1 c s2 =>
            simp only [AbsFactSat] at hgs
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgc
            rcases hgc with ⟨⟨rfl, rfl⟩, hbw_le⟩
            rw [hidx_eq]
            exact spanInRanges_subspan hfs (by omega) hbw_pos (by omega)
          | _ => simp at hgc
        · rcases List.any_eq_true.mp h2 with ⟨g, hgm, hgc⟩
          have hgs := hs.facts_ok g hgm
          cases g with
          | eqSumConst d sBase cOff =>
            simp only [AbsFactSat] at hgs
            simp only [Bool.and_eq_true, beq_iff_eq] at hgc
            rcases hgc with ⟨rfl, h3⟩
            rcases List.any_eq_true.mp h3 with ⟨hf3, hfm3, hfc3⟩
            have hfs3 := hs.facts_ok hf3 hfm3
            cases hf3 with
            | sumConstLeSlot s1 cLim s2 =>
              simp only [AbsFactSat] at hfs3
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfc3
              rcases hfc3 with ⟨⟨rfl, rfl⟩, hcle⟩
              rw [hidx_eq]
              exact spanInRanges_subspan hfs (by omega) hbw_pos (by omega)
            | _ => simp at hfc3
          | _ => simp at hgc
      · exact Bool.noConfusion hfc
    | _ => simp at hfc

private theorem checkSliceArg_sat {pre a0 a1 a2 a3 initMem readable env mem st ptrSlot lenSlot maxLen}
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st)
    (hmax_lt : maxLen < 2 ^ 62)
    (h : checkSliceArg st ptrSlot lenSlot maxLen = true) :
    (env lenSlot).toNat ≤ maxLen ∧ spanInRanges (env ptrSlot) (env lenSlot) readable := by
  unfold checkSliceArg at h
  dsimp only at h
  cases hub : getUpperBound st lenSlot with
  | none => rw [hub] at h; simp at h
  | some hi =>
    rw [hub] at h; dsimp only at h
    have hlen_le_hi : (env lenSlot).toNat ≤ hi := getUpperBound_sat hs hub
    by_cases hhi_le : hi ≤ maxLen
    · have hlen_le_max : (env lenSlot).toNat ≤ maxLen := Nat.le_trans hlen_le_hi hhi_le
      refine ⟨hlen_le_max, ?_⟩
      simp only [decide_eq_true hhi_le, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · rename_i hcont
        exact hs.facts_ok (.spanSlot ptrSlot lenSlot) (List.contains_iff_mem.mp hcont)
      · split at h
        · rename_i hcov
          have hspan := checkSpanConstCover_sat hs hcov (by omega)
          have hslice := spanInRanges_slice (off := 0) (subLen := env lenSlot) hspan (by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          simpa [BitVec.add_zero] using hslice
        · cases hpv : getAbsSlot st ptrSlot with
          | ptrPlusConst bArg off =>
            rw [hpv] at h; dsimp only at h
            have hptr_eq := getAbsSlot_sat hs ptrSlot; rw [hpv] at hptr_eq; simp only [AbsValSat] at hptr_eq
            rcases List.any_eq_true.mp h with ⟨p, hpm, hpc⟩
            have hps := hs.slots_ok p hpm
            cases hp2 : p.2 with
            | entryArg i =>
              rw [hp2] at hpc hps; simp only [AbsValSat] at hps
              simp only [Bool.and_eq_true, beq_iff_eq] at hpc
              rcases hpc with ⟨rfl, hany⟩
              rcases List.any_eq_true.mp hany with ⟨f, hfm, hfc⟩
              have hfs := hs.facts_ok f hfm
              cases f with
              | spanSlot bp bl =>
                simp only [AbsFactSat] at hfs
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq] at hfc
                rcases hfc with ⟨rfl, hlo_ok | hsum_any⟩
                · have hlo := getLowerBound_sat (s := bl) hs
                  rw [hptr_eq, ← hps]
                  exact spanInRanges_slice hfs (by omega)
                · rcases List.any_eq_true.mp hsum_any with ⟨g, hgm, hgc⟩
                  have hgs := hs.facts_ok g hgm
                  cases g with
                  | sumConstLeSlot s1 c s2 =>
                    simp only [AbsFactSat] at hgs
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgc
                    rcases hgc with ⟨⟨rfl, rfl⟩, hoff_le⟩
                    rw [hptr_eq, ← hps]
                    exact spanInRanges_slice hfs (by omega)
                  | _ => simp at hgc
              | _ => simp at hfc
            | _ => rw [hp2] at hpc; simp at hpc
          | ptrPlusSlot bArg offSlot =>
            rw [hpv] at h; dsimp only at h
            have hptr_eq := getAbsSlot_sat hs ptrSlot; rw [hpv] at hptr_eq; simp only [AbsValSat] at hptr_eq
            rcases List.any_eq_true.mp h with ⟨p, hpm, hpc⟩
            have hps := hs.slots_ok p hpm
            cases hp2 : p.2 with
            | entryArg i =>
              rw [hp2] at hpc hps; simp only [AbsValSat] at hps
              simp only [Bool.and_eq_true, beq_iff_eq] at hpc
              rcases hpc with ⟨rfl, hany⟩
              rcases List.any_eq_true.mp hany with ⟨f, hfm, hfc⟩
              have hfs := hs.facts_ok f hfm
              cases f with
              | spanSlot bp bl =>
                simp only [AbsFactSat] at hfs
                simp only [Bool.and_eq_true, beq_iff_eq] at hfc
                rcases hfc with ⟨rfl, hcont⟩
                have hsum := hs.facts_ok (.sumSlotLeSlot offSlot lenSlot bl) (List.contains_iff_mem.mp hcont)
                simp only [AbsFactSat] at hsum
                rw [hptr_eq, ← hps, ← bv64_ofNat_toNat_eq (env offSlot)]
                exact spanInRanges_slice hfs (by omega)
              | _ => simp at hfc
            | _ => rw [hp2] at hpc; simp at hpc
          | _ => rw [hpv] at h; simp at h
    · simp [decide_eq_false hhi_le] at h

private theorem checkCallPre_sat {pre a0 a1 a2 a3 initMem readable writable env mem st args cpre}
    (hpre : EntryPreSatRaw pre a0 a1 a2 a3 initMem readable writable)
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st)
    (h : checkCallPre pre st args cpre = true) :
    EntryPreSatRaw cpre
      (evalArgAt env args 0) (evalArgAt env args 1) (evalArgAt env args 2) (evalArgAt env args 3)
      mem readable writable := by
  have harg_eval : ∀ (i s : Nat), args[i]? = some s →
      i < 4 → argAt4 (evalArgAt env args 0) (evalArgAt env args 1) (evalArgAt env args 2) (evalArgAt env args 3) i = env s := by
    intro i s hget hi
    match i with
    | 0 => simp [argAt4, evalArgAt, hget]
    | 1 => simp [argAt4, evalArgAt, hget]
    | 2 => simp [argAt4, evalArgAt, hget]
    | 3 => simp [argAt4, evalArgAt, hget]
    | k + 4 => omega
  have hlt4_of_some : ∀ {i s : Nat}, args.length ≤ 4 → args[i]? = some s → i < 4 := by
    intro i s hlen hg
    by_cases hlt : i < args.length
    · omega
    · rw [List.getElem?_eq_none (by omega)] at hg; cases hg
  unfold checkCallPre at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨halen, hrc⟩, hwc⟩, hsl⟩, htbl⟩, hab⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp' := hrc p hp
    cases hg : args[p.1]? with
    | none => rw [hg] at hp'; simp at hp'
    | some s =>
      rw [hg] at hp'; dsimp only at hp'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
      have hcov := checkSpanConstCover_sat hs hp'.2 (by omega)
      rw [harg_eval p.1 s hg (hlt4_of_some halen hg)]; exact ⟨hp'.1, hcov⟩
  · intro p hp
    have hp' := hwc p hp
    cases hg : args[p.1]? with
    | none => rw [hg] at hp'; simp at hp'
    | some s =>
      rw [hg] at hp'; dsimp only at hp'
      cases hsv : getAbsSlot st s with
      | entryArg i =>
        rw [hsv] at hp'
        have hsat := getAbsSlot_sat hs s; rw [hsv] at hsat; simp only [AbsValSat] at hsat
        have hmem_w : (i, p.2) ∈ pre.writableConst := List.contains_iff_mem.mp hp'
        have hw_sat := hpre.2.1 (i, p.2) hmem_w
        rw [harg_eval p.1 s hg (hlt4_of_some halen hg), hsat]; exact hw_sat
      | _ => rw [hsv] at hp'; simp at hp'
  · intro s hsm
    have hs' := hsl s hsm
    cases hg1 : args[s.1]? with
    | none => rw [hg1] at hs'; simp at hs'
    | some pS =>
      rw [hg1] at hs'
      cases hg2 : args[s.2.1]? with
      | none => rw [hg2] at hs'; simp at hs'
      | some lS =>
        rw [hg2] at hs'; dsimp only at hs'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hs'
        have hsc := checkSliceArg_sat hs hs'.1 hs'.2
        rw [harg_eval s.1 pS hg1 (hlt4_of_some halen hg1),
            harg_eval s.2.1 lS hg2 (hlt4_of_some halen hg2)]
        exact ⟨hs'.1, hsc.1, hsc.2⟩
  · intro t ht
    cases hts : cpre.readableTables with
    | nil => rw [hts] at ht; cases ht
    | cons _ _ => rw [hts] at htbl; simp at htbl
  · intro b hb
    have hb' := hab b hb
    cases hg : args[b.1]? with
    | none => rw [hg] at hb'; simp at hb'
    | some s =>
      rw [hg] at hb'; dsimp only at hb'; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
      cases hub : getUpperBound st s with
      | none => rw [hub] at hb'; simp at hb'
      | some hi =>
        rw [hub] at hb'; dsimp only at hb'; simp only [decide_eq_true_eq] at hb'
        have hlo := getLowerBound_sat (s := s) hs
        have hhi := getUpperBound_sat hs hub
        rw [harg_eval b.1 s hg (hlt4_of_some halen hg)]; exact ⟨by omega, by omega⟩

private theorem joinAbsState_sat_left {pre a0 a1 a2 a3 initMem readable env mem stT stE}
    (hsT : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem stT) :
    AbsStateSat pre a0 a1 a2 a3 initMem readable env mem (joinAbsState stT stE) := by
  unfold joinAbsState
  dsimp only
  have hlifted_aux : ∀ (zeros : List Nat) (baseFs : List AbsFact) (stOther : AbsState)
      (initG : List (Nat × List AbsFact)),
      (∀ flag ∈ zeros, env flag = 0#64) →
      (∀ g ∈ initG, env g.1 ≠ 0#64 → ∀ f ∈ g.2, AbsFactSat readable env f) →
      ∀ g ∈ zeros.foldl (fun acc flag =>
        let fs := mergeFacts (getGuardFacts stOther.guardTrue flag) baseFs
        let prev := getGuardFacts acc flag
        setGuardFacts acc flag (mergeFacts fs prev)) initG,
        env g.1 ≠ 0#64 → ∀ f ∈ g.2, AbsFactSat readable env f := by
    intro zeros baseFs stOther
    induction zeros with
    | nil => intro initG _ hinit; exact hinit
    | cons z zs ih =>
      intro initG hz hinit
      simp only [List.foldl_cons]
      apply ih _ (fun fl hfl => hz fl (List.mem_cons_of_mem _ hfl))
      intro g hg hnz f hf
      rcases setGuardFacts_mem hg with ⟨hge, _⟩ | ⟨hgm, _⟩
      · exact absurd (hz z (List.mem_cons_self ..)) (by rw [← hge]; exact hnz)
      · exact hinit g hgm hnz f hf
  have hlifted_from_self : ∀ (zeros : List Nat) (initG : List (Nat × List AbsFact)),
      (∀ g ∈ initG, env g.1 ≠ 0#64 → ∀ f ∈ g.2, AbsFactSat readable env f) →
      ∀ g ∈ zeros.foldl (fun acc flag =>
        let fs := mergeFacts (getGuardFacts stT.guardTrue flag)
          (mergeFacts (slotRangeFacts (stT.slots.filter (fun p => getAbsSlot stE p.1 != p.2))) stT.facts)
        let prev := getGuardFacts acc flag
        setGuardFacts acc flag (mergeFacts fs prev)) initG,
        env g.1 ≠ 0#64 → ∀ f ∈ g.2, AbsFactSat readable env f := by
    intro zeros
    induction zeros with
    | nil => intro initG hinit; exact hinit
    | cons z zs ih =>
      intro initG hinit
      simp only [List.foldl_cons]
      apply ih
      intro g hg hnz f hf
      rcases setGuardFacts_mem hg with ⟨hge, hgf⟩ | ⟨hgm, _⟩
      · rw [hgf] at hf
        rcases mergeFacts_mem hf with h1 | hprev
        · rcases mergeFacts_mem h1 with hgt | hbase
          · exact getGuardTrue_sat hsT (by rw [← hge]; exact hnz) hgt
          · rcases mergeFacts_mem hbase with hr | hfa
            · exact slotRangeFacts_sat_of (fun p hp => hsT.slots_ok p (List.mem_filter.mp hp).1) hr
            · exact hsT.facts_ok f hfa
        · rcases getGuardFacts_mem hprev with ⟨gp, hgp, hgpe, hfgp⟩
          exact hinit gp hgp (by rw [hgpe, ← hge]; exact hnz) f hfgp
      · exact hinit g hgm hnz f hf
  refine ⟨fun h => hsT.memClean_ok (Bool.and_eq_true _ _ |>.mp h).1, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hsT.slots_ok p (List.mem_filter.mp hp).1
  · intro f hf
    exact hsT.facts_ok f (List.mem_filter.mp hf).1
  · intro g hg hnz f hf
    have hg' := (List.mem_filter.mp hg).1
    apply hlifted_from_self _ _ _ g hg' hnz f hf
    apply hlifted_aux
    · intro fl hfl
      rcases List.mem_filterMap.mp hfl with ⟨p, hpm, hpe⟩
      split at hpe
      · rename_i hzv
        injection hpe with hfl_eq; subst hfl_eq
        have hps := hsT.slots_ok p hpm
        rw [eq_of_beq (Bool.and_eq_true _ _ |>.mp hzv).1] at hps
        exact hps
      · cases hpe
    · intro g0 hg0 hnz0 f0 hf0
      rcases List.mem_map.mp hg0 with ⟨p, hpm, rfl⟩
      exact hsT.guardTrue_ok p hpm hnz0 f0 (List.mem_filter.mp hf0).1
  · intro g hg hz f hf
    have hg' := (List.mem_filter.mp hg).1
    rcases List.mem_map.mp hg' with ⟨p, hpm, rfl⟩
    exact hsT.guardFalse_ok p hpm hz f (List.mem_filter.mp hf).1

private theorem joinAbsState_sat_right {pre a0 a1 a2 a3 initMem readable env mem stT stE}
    (hsE : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem stE) :
    AbsStateSat pre a0 a1 a2 a3 initMem readable env mem (joinAbsState stT stE) := by
  unfold joinAbsState
  dsimp only
  have hlifted_from_self : ∀ (zeros : List Nat) (initG : List (Nat × List AbsFact)),
      (∀ g ∈ initG, env g.1 ≠ 0#64 → ∀ f ∈ g.2, AbsFactSat readable env f) →
      ∀ g ∈ zeros.foldl (fun acc flag =>
        let fs := mergeFacts (getGuardFacts stE.guardTrue flag)
          (mergeFacts (slotRangeFacts (stE.slots.filter (fun p => getAbsSlot stT p.1 != p.2))) stE.facts)
        let prev := getGuardFacts acc flag
        setGuardFacts acc flag (mergeFacts fs prev)) initG,
        env g.1 ≠ 0#64 → ∀ f ∈ g.2, AbsFactSat readable env f := by
    intro zeros
    induction zeros with
    | nil => intro initG hinit; exact hinit
    | cons z zs ih =>
      intro initG hinit
      simp only [List.foldl_cons]
      apply ih
      intro g hg hnz f hf
      rcases setGuardFacts_mem hg with ⟨hge, hgf⟩ | ⟨hgm, _⟩
      · rw [hgf] at hf
        rcases mergeFacts_mem hf with h1 | hprev
        · rcases mergeFacts_mem h1 with hgt | hbase
          · exact getGuardTrue_sat hsE (by rw [← hge]; exact hnz) hgt
          · rcases mergeFacts_mem hbase with hr | hfa
            · exact slotRangeFacts_sat_of (fun p hp => hsE.slots_ok p (List.mem_filter.mp hp).1) hr
            · exact hsE.facts_ok f hfa
        · rcases getGuardFacts_mem hprev with ⟨gp, hgp, hgpe, hfgp⟩
          exact hinit gp hgp (by rw [hgpe, ← hge]; exact hnz) f hfgp
      · exact hinit g hgm hnz f hf
  have hlifted_zero : ∀ (zeros : List Nat) (baseFs : List AbsFact) (stOther : AbsState)
      (initG : List (Nat × List AbsFact)),
      (∀ flag ∈ zeros, env flag = 0#64) →
      (∀ g ∈ initG, env g.1 ≠ 0#64 → ∀ f ∈ g.2, AbsFactSat readable env f) →
      ∀ g ∈ zeros.foldl (fun acc flag =>
        let fs := mergeFacts (getGuardFacts stOther.guardTrue flag) baseFs
        let prev := getGuardFacts acc flag
        setGuardFacts acc flag (mergeFacts fs prev)) initG,
        env g.1 ≠ 0#64 → ∀ f ∈ g.2, AbsFactSat readable env f := by
    intro zeros baseFs stOther
    induction zeros with
    | nil => intro initG _ hinit; exact hinit
    | cons z zs ih =>
      intro initG hz hinit
      simp only [List.foldl_cons]
      apply ih _ (fun fl hfl => hz fl (List.mem_cons_of_mem _ hfl))
      intro g hg hnz f hf
      rcases setGuardFacts_mem hg with ⟨hge, _⟩ | ⟨hgm, _⟩
      · exact absurd (hz z (List.mem_cons_self ..)) (by rw [← hge]; exact hnz)
      · exact hinit g hgm hnz f hf
  refine ⟨fun h => hsE.memClean_ok (Bool.and_eq_true _ _ |>.mp h).2, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hcond := (List.mem_filter.mp hp).2
    have hsat := getAbsSlot_sat hsE p.1
    rw [eq_of_beq hcond] at hsat
    exact hsat
  · intro f hf
    exact hsE.facts_ok f (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)
  · intro g hg hnz f hf
    have hg' := (List.mem_filter.mp hg).1
    apply hlifted_zero _ _ _ _ _ _ g hg' hnz f hf
    · intro fl hfl
      rcases List.mem_filterMap.mp hfl with ⟨p, hpm, hpe⟩
      split at hpe
      · rename_i hzv
        injection hpe with hfl_eq; subst hfl_eq
        have hps := hsE.slots_ok p hpm
        rw [eq_of_beq (Bool.and_eq_true _ _ |>.mp hzv).1] at hps
        exact hps
      · cases hpe
    · apply hlifted_from_self
      intro g0 hg0 hnz0 f0 hf0
      rcases List.mem_map.mp hg0 with ⟨p, hpm, rfl⟩
      exact getGuardTrue_sat hsE hnz0 (List.contains_iff_mem.mp (List.mem_filter.mp hf0).2)
  · intro g hg hz f hf
    have hg' := (List.mem_filter.mp hg).1
    rcases List.mem_map.mp hg' with ⟨p, hpm, rfl⟩
    exact getGuardFalse_sat hsE hz (List.contains_iff_mem.mp (List.mem_filter.mp hf).2)

private theorem absSubsumes_sat {pre a0 a1 a2 a3 initMem readable env mem stA stB}
    (hsA : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem stA)
    (hsub : absSubsumes stA stB = true) :
    AbsStateSat pre a0 a1 a2 a3 initMem readable env mem stB := by
  unfold absSubsumes at hsub
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hsub
  rcases hsub with ⟨⟨⟨⟨hclean, hslots⟩, hfacts⟩, hgt⟩, hgf⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hb
    rcases hclean with hf | ha
    · rw [hb] at hf; cases hf
    · exact hsA.memClean_ok ha
  · intro p hp
    have heq := eq_of_beq (hslots p hp)
    have hsat := getAbsSlot_sat hsA p.1
    rw [heq] at hsat; exact hsat
  · intro f hf
    exact hsA.facts_ok f (List.contains_iff_mem.mp (hfacts f hf))
  · intro g hg hnz f hf
    exact getGuardTrue_sat hsA hnz (List.contains_iff_mem.mp (hgt g hg f hf))
  · intro g hg hz f hf
    exact getGuardFalse_sat hsA hz (List.contains_iff_mem.mp (hgf g hg f hf))

private theorem widenForLoop_sat {pre a0 a1 a2 a3 initMem readable env mem st iterSlot body nv}
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st) :
    AbsStateSat pre a0 a1 a2 a3 initMem readable (updateSlot env iterSlot nv) mem
      (widenForLoop st iterSlot body) := by
  unfold widenForLoop
  refine ⟨hs.memClean_ok, ?_, ?_, (fun _ h _ _ _ => by cases h), (fun _ h _ _ _ => by cases h)⟩
  · intro p hp
    rcases List.mem_filter.mp hp with ⟨hpm, hkeep⟩
    have hps := hs.slots_ok p hpm
    by_cases hpi : p.1 = iterSlot
    · simp [hpi] at hkeep
    · have hupd : updateSlot env iterSlot nv p.1 = env p.1 := by simp [updateSlot, beq_false_of_ne hpi]
      rw [hupd]
      have hnot : absValMentions iterSlot p.2 = false := by
        cases hv : p.2 with
        | ptrPlusSlot bArg offS =>
          rw [hv] at hkeep
          simp only [beq_false_of_ne hpi, Bool.false_eq_true, ↓reduceIte] at hkeep
          split at hkeep
          · simp only [Bool.and_eq_true, bne_iff_ne] at hkeep
            exact beq_false_of_ne hkeep.1
          · simp at hkeep
        | tableIndirLen tIdx eS =>
          rw [hv] at hkeep
          simp only [beq_false_of_ne hpi, Bool.false_eq_true, ↓reduceIte] at hkeep
          split at hkeep
          · simp only [Bool.and_eq_true, bne_iff_ne] at hkeep
            exact beq_false_of_ne hkeep.1
          · simp at hkeep
        | _ => rfl
      exact absValSat_update_unmentioned hnot hps
  · intro f hf
    rcases List.mem_filter.mp hf with ⟨hfm, hunmod⟩
    have hfs := hs.facts_ok f hfm
    have hnot : absFactMentions iterSlot f = false := by
      cases f <;> simp only [Bool.and_eq_true, bne_iff_ne] at hunmod <;>
        simp [absFactMentions, beq_false_of_ne, hunmod]
    exact absFactSat_update_unmentioned hnot hfs

private theorem evalBinOpAbs_sat {pre a0 a1 a2 a3 initMem readable writable env mem st op dst lhs rhs}
    (hpre : EntryPreSatRaw pre a0 a1 a2 a3 initMem readable writable)
    (hs : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st) :
    AbsStateSat pre a0 a1 a2 a3 initMem readable
      (updateSlot env dst (evalScalarBinOp op (env lhs) (env rhs))) mem
      (evalBinOpAbs pre st op dst lhs rhs) := by
  let nv := evalScalarBinOp op (env lhs) (env rhs)
  let env' := updateSlot env dst nv
  change AbsStateSat pre a0 a1 a2 a3 initMem readable env' mem (evalBinOpAbs pre st op dst lhs rhs)
  unfold evalBinOpAbs
  dsimp only
  -- Step 1: Prove `AbsValSat` for `newVal` on `nv`
  have hnewVal : AbsValSat pre a0 a1 a2 a3 mem env'
      (match op with
       | .add =>
         match getAbsSlot st lhs, getAbsSlot st rhs with
         | .entryArg bArg, .tableByteOff tblIdx =>
           match pre.readableTables[tblIdx]? with
           | some t => if t.baseArgIdx == bArg then .tableEntryPtr tblIdx else .top
           | none => .top
         | .entryArg bArg, _ =>
           match getConstNat st rhs with
           | some c => if c < 2 ^ 32 then .ptrPlusConst bArg c else .top
           | none => if rhs != dst then .ptrPlusSlot bArg rhs else .top
         | _, _ =>
           match getUpperBound st lhs, getUpperBound st rhs with
           | some a, some b => if a + b < 2 ^ 64 then .range (getLowerBound st lhs + getLowerBound st rhs) (a + b) else .top
           | _, _ => .top
       | .sub =>
         if st.facts.contains (.slotLeSlot rhs lhs) then
           match getUpperBound st lhs with
           | some a => .range 0 a
           | none => .top
         else .top
       | .band =>
         match getAbsSlot st rhs with
         | .entryArg mArg =>
           match pre.readableTables.findIdx? (fun t => t.maskArgIdx == mArg) with
           | some tblIdx => .tableIdx tblIdx
           | none =>
             match getUpperBound st rhs with
             | some b => .range 0 b
             | none => .top
         | _ =>
           match getUpperBound st lhs, getUpperBound st rhs with
           | some a, some b => .range 0 (Nat.min a b)
           | some a, none => .range 0 a
           | none, some b => .range 0 b
           | none, none => .top
       | .bor =>
         match getUpperBound st lhs, getUpperBound st rhs with
         | some a, some b => if a + b < 2 ^ 64 then .range 0 (a + b) else .top
         | _, _ => .top
       | .shl =>
         match getAbsSlot st lhs, getConstNat st rhs with
         | .tableIdx tblIdx, some sh =>
           match pre.readableTables[tblIdx]? with
           | some t => if t.strideShift == sh then .tableByteOff tblIdx else .top
           | none => .top
         | _, some sh =>
           if sh < 30 then
             match getUpperBound st lhs with
             | some a => if a * 2 ^ sh < 2 ^ 64 then .range (getLowerBound st lhs * 2 ^ sh) (a * 2 ^ sh) else .top
             | none => .top
           else .top
         | _, none => .top
       | .shr =>
         match getConstNat st rhs with
         | some sh =>
           if sh < 64 then
             match getUpperBound st lhs with
             | some a => .range (getLowerBound st lhs / 2 ^ sh) (a / 2 ^ sh)
             | none => .top
           else .top
         | none => .top
       | .eq | .ne | .ult | .ule | .slt | .sle => .range 0 1
       | _ => .top) nv := by
    cases op with
    | add =>
      dsimp only
      have hl_sat := getAbsSlot_sat hs lhs
      have hr_sat := getAbsSlot_sat hs rhs
      have hadd_range : ∀ a b, getUpperBound st lhs = some a → getUpperBound st rhs = some b →
          a + b < 2 ^ 64 →
          getLowerBound st lhs + getLowerBound st rhs ≤ (env lhs + env rhs).toNat ∧
          (env lhs + env rhs).toNat ≤ a + b := by
        intro a b ha hb hlt
        have h1 := getLowerBound_sat (s := lhs) hs
        have h2 := getLowerBound_sat (s := rhs) hs
        have h3 := getUpperBound_sat hs ha
        have h4 := getUpperBound_sat hs hb
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
        exact ⟨by omega, by omega⟩
      cases hlv : getAbsSlot st lhs with
      | entryArg bArg =>
        rw [hlv] at hl_sat; simp only [AbsValSat] at hl_sat
        cases hrv : getAbsSlot st rhs with
        | tableByteOff tblIdx =>
          rw [hrv] at hr_sat
          cases ht : pre.readableTables[tblIdx]? with
          | none => simp only [ht, AbsValSat]
          | some t =>
            simp only [ht]
            by_cases hbe : (t.baseArgIdx == bArg) = true
            · simp only [hbe, ↓reduceIte, AbsValSat]
              have hb_eq : t.baseArgIdx = bArg := eq_of_beq hbe
              rcases hr_sat with ⟨t', idxV, ht', hidxV, hr_eq⟩
              rw [ht] at ht'; injection ht' with hteq; subst hteq
              exact ⟨t, idxV, ht, hidxV, by simp only [nv, evalScalarBinOp, hl_sat, hr_eq, hb_eq]⟩
            · simp only [ite_eq_right (fun h => absurd h hbe), AbsValSat]
        | _ =>
          dsimp only
          cases hrc : getConstNat st rhs with
          | some c =>
            dsimp only
            by_cases hc32 : c < 2 ^ 32
            · simp only [hc32, ↓reduceIte]
              have hcs := (getConstNat_sat hs hrc).2
              simp only [AbsValSat, nv, evalScalarBinOp, hl_sat, hcs]
            · simp only [hc32, ↓reduceIte]; trivial
          | none =>
            dsimp only
            by_cases hne : (rhs != dst) = true
            · simp only [hne, ↓reduceIte]
              have hne' : rhs ≠ dst := bne_iff_ne.mp hne
              simp only [AbsValSat, nv, evalScalarBinOp, env', updateSlot, beq_false_of_ne hne', Bool.false_eq_true, ↓reduceIte, hl_sat]
            · simp only [hne]; trivial
      | _ =>
        dsimp only
        cases ha : getUpperBound st lhs with
        | none => simp only [AbsValSat]
        | some a =>
          cases hb : getUpperBound st rhs with
          | none => simp only [AbsValSat]
          | some b =>
            dsimp only
            split
            · rename_i hlt; exact hadd_range a b ha hb hlt
            · simp only [AbsValSat]
    | sub =>
      dsimp only
      split
      · rename_i hle
        cases ha : getUpperBound st lhs with
        | none => simp only [AbsValSat]
        | some a =>
          have hle_s := hs.facts_ok (.slotLeSlot rhs lhs) (List.contains_iff_mem.mp hle)
          simp only [AbsFactSat] at hle_s
          have hhi := getUpperBound_sat hs ha
          have hl_lt := (env lhs).isLt
          have hr_lt := (env rhs).isLt
          simp only [AbsValSat, nv, evalScalarBinOp]
          rw [BitVec.toNat_sub]
          have hsub : (2 ^ 64 - (env rhs).toNat + (env lhs).toNat) % 2 ^ 64 = (env lhs).toNat - (env rhs).toNat := by
            have : 2 ^ 64 - (env rhs).toNat + (env lhs).toNat = 2 ^ 64 + ((env lhs).toNat - (env rhs).toNat) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hsub]; exact ⟨Nat.zero_le _, by omega⟩
      · simp only [AbsValSat]
    | band =>
      dsimp only
      cases hrv : getAbsSlot st rhs with
      | entryArg mArg =>
        have hr_sat := getAbsSlot_sat hs rhs; rw [hrv] at hr_sat; simp only [AbsValSat] at hr_sat
        cases hfi : pre.readableTables.findIdx? (fun t => t.maskArgIdx == mArg) with
        | some tblIdx =>
          simp only [hfi, AbsValSat]
          have hlt : tblIdx < pre.readableTables.length := by
            have := List.findIdx?_eq_some_iff_findIdx_eq.mp hfi; omega
          have hpred : (pre.readableTables[tblIdx]'hlt).maskArgIdx == mArg :=
            (List.findIdx?_eq_some_iff_getElem.mp hfi).2.1
          have hget : pre.readableTables[tblIdx]? = some (pre.readableTables[tblIdx]'hlt) :=
            List.getElem?_eq_getElem hlt
          refine ⟨pre.readableTables[tblIdx]'hlt, hget, ?_⟩
          rw [eq_of_beq hpred, ← hr_sat]
          exact bv64_land_le_right (env lhs) (env rhs)
        | none =>
          simp only [hfi]
          cases hb : getUpperBound st rhs with
          | none => simp only [AbsValSat]
          | some b =>
            simp only [AbsValSat]
            have hhi := getUpperBound_sat hs hb
            exact ⟨Nat.zero_le _, Nat.le_trans (bv64_land_le_right _ _) hhi⟩
      | _ =>
        dsimp only
        cases ha : getUpperBound st lhs with
        | some a =>
          have hha := getUpperBound_sat hs ha
          cases hb : getUpperBound st rhs with
          | some b =>
            have hhb := getUpperBound_sat hs hb
            exact ⟨Nat.zero_le _, Nat.le_min.mpr ⟨Nat.le_trans (bv64_land_le_left _ _) hha, Nat.le_trans (bv64_land_le_right _ _) hhb⟩⟩
          | none => exact ⟨Nat.zero_le _, Nat.le_trans (bv64_land_le_left _ _) hha⟩
        | none =>
          cases hb : getUpperBound st rhs with
          | some b => exact ⟨Nat.zero_le _, Nat.le_trans (bv64_land_le_right _ _) (getUpperBound_sat hs hb)⟩
          | none => simp only [AbsValSat]
    | bor =>
      dsimp only
      cases ha : getUpperBound st lhs with
      | none => simp only [AbsValSat]
      | some a =>
        cases hb : getUpperBound st rhs with
        | none => simp only [AbsValSat]
        | some b =>
          dsimp only
          split
          · exact ⟨Nat.zero_le _, Nat.le_trans (bv64_lor_le_add _ _) (Nat.add_le_add (getUpperBound_sat hs ha) (getUpperBound_sat hs hb))⟩
          · simp only [AbsValSat]
    | shl =>
      dsimp only
      cases hlv : getAbsSlot st lhs with
      | tableIdx tblIdx =>
        have hl_sat := getAbsSlot_sat hs lhs; rw [hlv] at hl_sat
        cases hrc : getConstNat st rhs with
        | none => simp only [AbsValSat]
        | some sh =>
          dsimp only
          cases ht : pre.readableTables[tblIdx]? with
          | none => trivial
          | some t =>
            dsimp only
            by_cases hsheq : (t.strideShift == sh) = true
            · simp only [hsheq, ↓reduceIte]
              have hsh_eq : t.strideShift = sh := eq_of_beq hsheq
              rcases hl_sat with ⟨t', ht', hidx_le⟩
              rw [ht] at ht'; injection ht' with hteq; subst hteq
              have htsat := hpre.2.2.2.1 t (List.mem_of_getElem? ht)
              have hsh_lt : t.strideShift < 30 := htsat.1
              have htot_lt : (t.maxMask + 1) * 2 ^ t.strideShift < 2 ^ 62 := htsat.2.2.1
              have hrc_nat := (getConstNat_sat hs hrc).1
              have hsh_lt64 : (env rhs).toNat % 64 = t.strideShift := by rw [hrc_nat, ← hsh_eq, Nat.mod_eq_of_lt (by omega)]
              have hno : (env lhs).toNat * 2 ^ t.strideShift < 2 ^ 64 := by
                have h1 : (env lhs).toNat ≤ t.maxMask := Nat.le_trans hidx_le htsat.2.1
                have h2 : (env lhs).toNat * 2 ^ t.strideShift ≤ (t.maxMask + 1) * 2 ^ t.strideShift :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
              refine ⟨t, (env lhs).toNat, ht, hidx_le, ?_⟩
              apply BitVec.eq_of_toNat_eq
              simp only [nv, evalScalarBinOp, hsh_lt64]
              rw [bv64_shl_toNat _ _ hno, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hno]
            · simp only [hsheq]; trivial
      | _ =>
        cases hrc : getConstNat st rhs with
        | none => simp only [AbsValSat]
        | some sh =>
          dsimp only
          split
          · rename_i hsh30
            cases ha : getUpperBound st lhs with
            | none => simp only [AbsValSat]
            | some a =>
              dsimp only
              split
              · rename_i hno
                have hlo := getLowerBound_sat (s := lhs) hs
                have hhi := getUpperBound_sat hs ha
                have hrc_nat := (getConstNat_sat hs hrc).1
                have hsh_mod : (env rhs).toNat % 64 = sh := by rw [hrc_nat, Nat.mod_eq_of_lt (by omega)]
                have hno_cur : (env lhs).toNat * 2 ^ sh < 2 ^ 64 :=
                  Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ hhi) hno
                simp only [AbsValSat, nv, evalScalarBinOp, hsh_mod]
                rw [bv64_shl_toNat _ _ hno_cur]
                exact ⟨Nat.mul_le_mul_right _ hlo, Nat.mul_le_mul_right _ hhi⟩
              · simp only [AbsValSat]
          · simp only [AbsValSat]
    | shr =>
      dsimp only
      cases hrc : getConstNat st rhs with
      | none => simp only [AbsValSat]
      | some sh =>
        dsimp only
        split
        · rename_i hsh64
          cases ha : getUpperBound st lhs with
          | none => simp only [AbsValSat]
          | some a =>
            have hlo := getLowerBound_sat (s := lhs) hs
            have hhi := getUpperBound_sat hs ha
            have hrc_nat := (getConstNat_sat hs hrc).1
            have hsh_mod : (env rhs).toNat % 64 = sh := by rw [hrc_nat, Nat.mod_eq_of_lt hsh64]
            simp only [AbsValSat, nv, evalScalarBinOp, hsh_mod, bv64_shr_toNat]
            exact ⟨Nat.div_le_div_right hlo, Nat.div_le_div_right hhi⟩
        · simp only [AbsValSat]
    | eq | ne | ult | ule | slt | sle =>
      simp only [AbsValSat, nv, evalScalarBinOp]
      split <;> simp
    | mul | bxor => simp only [AbsValSat]
  have hst1 := setAbsSlotVal_sat (nv := nv) hs hnewVal
  -- Step 2 & 3: Prove `facts_ok`, `guardTrue_ok`, and `guardFalse_ok` directly on the goal
  refine ⟨hst1.memClean_ok, hst1.slots_ok, ?_, ?_, ?_⟩
  · refine (addFacts_sat hst1 ?_).facts_ok
    intro f hf
    by_cases hself : (lhs == dst || rhs == dst) = true
    · simp only [hself, ↓reduceIte] at hf; cases hf
    · simp only [hself, Bool.false_eq_true, ↓reduceIte] at hf
      simp only [Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hself
      have hl_upd : env' lhs = env lhs := by simp [env', updateSlot, beq_false_of_ne hself.1]
      have hr_upd : env' rhs = env rhs := by simp [env', updateSlot, beq_false_of_ne hself.2]
      have hd_upd : env' dst = nv := by simp [env', updateSlot]
      cases op with
      | add =>
        cases hlc : getConstNat st lhs with
        | some c =>
          rw [hlc] at hf
          cases hrb : getUpperBound st rhs with
          | some b =>
            rw [hrb] at hf; dsimp only at hf
            split at hf
            · rename_i hlt
              simp only [List.mem_singleton] at hf; subst hf
              have hc := (getConstNat_sat hs hlc).1
              have hb := getUpperBound_sat hs hrb
              simp only [AbsFactSat, updateSlot, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hself.2, Bool.false_eq_true, nv, evalScalarBinOp]
              rw [BitVec.toNat_add, hc, Nat.mod_eq_of_lt (by omega)]; omega
            · cases hf
          | none =>
            rw [hrb] at hf
            cases hrc : getConstNat st rhs with
            | some c2 =>
              rw [hrc] at hf
              cases hlb : getUpperBound st lhs with
              | some a =>
                rw [hlb] at hf; dsimp only at hf
                split at hf
                · rename_i hlt
                  simp only [List.mem_singleton] at hf; subst hf
                  have hc := (getConstNat_sat hs hrc).1
                  have ha := getUpperBound_sat hs hlb
                  simp only [AbsFactSat, updateSlot, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hself.1, Bool.false_eq_true, nv, evalScalarBinOp]
                  rw [BitVec.toNat_add, hc, Nat.mod_eq_of_lt (by omega)]
                · cases hf
              | none => rw [hlb] at hf; cases hf
            | none => rw [hrc] at hf; cases hf
        | none =>
          rw [hlc] at hf
          cases hrc : getConstNat st rhs with
          | some c =>
            rw [hrc] at hf
            cases hlb : getUpperBound st lhs with
            | some a =>
              rw [hlb] at hf; dsimp only at hf
              split at hf
              · rename_i hlt
                simp only [List.mem_singleton] at hf; subst hf
                have hc := (getConstNat_sat hs hrc).1
                have ha := getUpperBound_sat hs hlb
                simp only [AbsFactSat, updateSlot, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hself.1, Bool.false_eq_true, nv, evalScalarBinOp]
                rw [BitVec.toNat_add, hc, Nat.mod_eq_of_lt (by omega)]
              · cases hf
            | none => rw [hlb] at hf; cases hf
          | none => rw [hrc] at hf; cases hf
      | sub =>
        dsimp only at hf
        split at hf
        · rename_i hle_c
          have hle_s : (env rhs).toNat ≤ (env lhs).toNat :=
            hs.facts_ok (.slotLeSlot rhs lhs) (List.contains_iff_mem.mp hle_c)
          have hdiff : (env' rhs).toNat ≤ (env' lhs).toNat ∧ (env' dst).toNat = (env' lhs).toNat - (env' rhs).toNat := by
            rw [hl_upd, hr_upd, hd_upd]
            have hl_lt := (env lhs).isLt
            have hr_lt := (env rhs).isLt
            simp only [nv, evalScalarBinOp, BitVec.toNat_sub]
            have : 2 ^ 64 - (env rhs).toNat + (env lhs).toNat = 2 ^ 64 + ((env lhs).toNat - (env rhs).toNat) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            exact ⟨hle_s, rfl⟩
          have hfold_ok : ∀ (fs : List AbsFact) (acc : List AbsFact),
              (∀ x ∈ fs, AbsFactSat readable env x) →
              (∀ x ∈ acc, AbsFactSat readable env' x) →
              ∀ x ∈ fs.foldl (fun acc f =>
                match f with
                | .eqSumConst offS sA c =>
                  if sA == rhs && offS != dst then
                    st.facts.foldl (fun acc2 g =>
                      match g with
                      | .sumConstLeSlot sT c2 limS =>
                        if sT == lhs && limS != dst && c ≤ c2 then
                          addFactUnique (.sumSlotLeSlot offS dst limS) acc2
                        else acc2
                      | _ => acc2) acc
                  else acc
                | _ => acc) acc,
                AbsFactSat readable env' x := by
            intro fs
            induction fs with
            | nil => intro acc _ hacc x hx; exact hacc x hx
            | cons f0 rest ih =>
              intro acc hfs hacc x hx
              simp only [List.foldl_cons] at hx
              apply ih _ (fun y hy => hfs y (List.mem_cons_of_mem _ hy)) _ x hx
              intro y hy
              cases f0 with
              | eqSumConst offS sA c =>
                dsimp only at hy
                split at hy
                · rename_i hcond1
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond1
                  rcases hcond1 with ⟨rfl, hoff_ne⟩
                  have hf0_sat := hfs (.eqSumConst offS sA c) (List.mem_cons_self ..)
                  have aux2 : ∀ (gs : List AbsFact) (acc2 : List AbsFact),
                      (∀ g ∈ gs, AbsFactSat readable env g) →
                      (∀ z ∈ acc2, AbsFactSat readable env' z) →
                      ∀ z ∈ gs.foldl (fun a2 g =>
                        match g with
                        | .sumConstLeSlot sT c2 limS =>
                          if sT == lhs && limS != dst && c ≤ c2 then
                            addFactUnique (.sumSlotLeSlot offS dst limS) a2
                          else a2
                        | _ => a2) acc2,
                        AbsFactSat readable env' z := by
                    intro gs
                    induction gs with
                    | nil => intro a2 _ ha2 z hz; exact ha2 z hz
                    | cons g0 grest ihg =>
                      intro a2 hgs ha2 z hz
                      simp only [List.foldl_cons] at hz
                      apply ihg _ (fun w hw => hgs w (List.mem_cons_of_mem _ hw)) _ z hz
                      intro w hw
                      cases g0 with
                      | sumConstLeSlot sT c2 limS =>
                        dsimp only at hw
                        split at hw
                        · rename_i hcond2
                          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hcond2
                          rcases hcond2 with ⟨⟨rfl, hlim_ne⟩, hc_le⟩
                          rcases addFactUnique_mem hw with rfl | hwa2
                          · have hg0_sat := hgs (.sumConstLeSlot sT c2 limS) (List.mem_cons_self ..)
                            have hoff_u : env' offS = env offS := by simp [env', updateSlot, beq_false_of_ne hoff_ne]
                            have hlim_u : env' limS = env limS := by simp [env', updateSlot, beq_false_of_ne hlim_ne]
                            simp only [AbsFactSat, hoff_u, hlim_u]
                            rw [hdiff.2, hl_upd, hr_upd]
                            dsimp only [AbsFactSat] at hf0_sat hg0_sat
                            omega
                          · exact ha2 w hwa2
                        · exact ha2 w hw
                      | _ => exact ha2 w hw
                  exact aux2 st.facts acc hs.facts_ok hacc y hy
                · exact hacc y hy
              | _ => exact hacc y hy
          exact hfold_ok st.facts [.eqDiff dst lhs rhs] hs.facts_ok
            (fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hdiff) f hf
        · cases hf
      | _ => cases hf
  · intro g hg hnz f hf
    rcases setGuardFacts_mem hg with ⟨hge, hgf⟩ | ⟨hgm, _⟩
    · rw [hgf] at hf
      by_cases hself : (lhs == dst || rhs == dst) = true
      · simp only [hself, ↓reduceIte] at hf; cases hf
      · simp only [hself, Bool.false_eq_true, ↓reduceIte] at hf
        simp only [Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hself
        have hl_upd : env' lhs = env lhs := by simp [env', updateSlot, beq_false_of_ne hself.1]
        have hr_upd : env' rhs = env rhs := by simp [env', updateSlot, beq_false_of_ne hself.2]
        have hd_upd : env' dst = nv := by simp [env', updateSlot]
        cases op with
        | eq =>
          simp only [List.mem_singleton] at hf; subst hf
          rw [hge, hd_upd] at hnz
          simp only [nv, evalScalarBinOp] at hnz
          split at hnz
          · rename_i heq
            simp only [AbsFactSat, hl_upd, hr_upd]; exact eq_of_beq heq
          · exact absurd rfl hnz
        | _ => cases hf
    · exact hst1.guardTrue_ok g hgm hnz f hf
  · intro g hg hz f hf
    rcases setGuardFacts_mem hg with ⟨hge, hgf⟩ | ⟨hgm, _⟩
    · rw [hgf] at hf
      have hd_upd : env' dst = nv := by simp [env', updateSlot]
      cases op with
      | bor =>
        rcases List.mem_filter.mp hf with ⟨hfm, hnot⟩
        simp only [Bool.not_eq_true'] at hnot
        rw [hge, hd_upd] at hz
        simp only [nv, evalScalarBinOp] at hz
        rcases (bv64_or_eq_zero_iff (env lhs) (env rhs)).mp hz with ⟨hl0, hr0⟩
        apply absFactSat_update_unmentioned hnot
        rcases mergeFacts_mem hfm with h1 | h2
        · exact getGuardFalse_sat hs hl0 h1
        · exact getGuardFalse_sat hs hr0 h2
      | ult =>
        by_cases hself : (lhs == dst || rhs == dst) = true
        · simp only [hself, ↓reduceIte] at hf; cases hf
        · simp only [hself, Bool.false_eq_true, ↓reduceIte] at hf
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hself
          have hl_upd : env' lhs = env lhs := by simp [env', updateSlot, beq_false_of_ne hself.1]
          have hr_upd : env' rhs = env rhs := by simp [env', updateSlot, beq_false_of_ne hself.2]
          rw [hge, hd_upd] at hz
          simp only [nv, evalScalarBinOp] at hz
          have hge_lr : (env rhs).toNat ≤ (env lhs).toNat := by
            cases hult : BitVec.ult (env lhs) (env rhs) with
            | true => rw [hult] at hz; simp at hz
            | false =>
              simp only [BitVec.ult, decide_eq_false_iff_not] at hult
              omega
          let base1 := match getConstNat st rhs with
            | some c => addFactUnique (.constLe c lhs) [.slotLeSlot rhs lhs]
            | none => [.slotLeSlot rhs lhs]
          have hf2_ok : ∀ x ∈ (match getConstNat st lhs with | some c => addFactUnique (.slotLeConst rhs c) base1 | none => base1),
              AbsFactSat readable env' x := by
            have hbase_ok : ∀ x ∈ ([.slotLeSlot rhs lhs] : List AbsFact), AbsFactSat readable env' x := by
              intro x hx; simp only [List.mem_singleton] at hx; subst hx
              simp only [AbsFactSat, hl_upd, hr_upd]; exact hge_lr
            have hf1_ok : ∀ x ∈ base1, AbsFactSat readable env' x := by
              dsimp only [base1]
              cases hrc : getConstNat st rhs with
              | none => exact hbase_ok
              | some c =>
                intro x hx
                rcases addFactUnique_mem hx with rfl | hx'
                · simp only [AbsFactSat, hl_upd]; rw [← (getConstNat_sat hs hrc).1]; exact hge_lr
                · exact hbase_ok x hx'
            cases hlc : getConstNat st lhs with
            | none => exact hf1_ok
            | some c =>
              intro x hx
              rcases addFactUnique_mem hx with rfl | hx'
              · simp only [AbsFactSat, hr_upd]; rw [← (getConstNat_sat hs hlc).1]; exact hge_lr
              · exact hf1_ok x hx'
          have hfold_ok : ∀ (fs : List AbsFact) (acc : List AbsFact),
              (∀ y ∈ fs, AbsFactSat readable env y) →
              (∀ y ∈ acc, AbsFactSat readable env' y) →
              ∀ y ∈ fs.foldl (fun acc f0 =>
                match f0 with
                | .eqSumConst d sA c =>
                  if d == rhs && sA != dst then
                    let acc1 := addFactUnique (.sumConstLeSlot sA c lhs) acc
                    let acc2 := addFactUnique (.slotLeSlot sA lhs) acc1
                    st.facts.foldl (fun acc3 g0 =>
                      match g0 with
                      | .eqSumConst d2 sB c2 =>
                        if d2 == sA && sB != dst then addFactUnique (.sumConstLeSlot sB (c2 + c) lhs) acc3
                        else acc3
                      | _ => acc3) acc2
                  else acc
                | _ => acc) acc,
                AbsFactSat readable env' y := by
            intro fs
            induction fs with
            | nil => intro acc _ hacc y hy; exact hacc y hy
            | cons f0 rest ih =>
              intro acc hfs hacc y hy
              simp only [List.foldl_cons] at hy
              apply ih _ (fun z hzm => hfs z (List.mem_cons_of_mem _ hzm)) _ y hy
              intro z hzm
              cases f0 with
              | eqSumConst d sA c =>
                dsimp only at hzm
                split at hzm
                · rename_i hcond1
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond1
                  rcases hcond1 with ⟨rfl, hsa_ne⟩
                  have hf0_sat := hfs (.eqSumConst d sA c) (List.mem_cons_self ..)
                  have hsa_upd : env' sA = env sA := by simp [env', updateSlot, beq_false_of_ne hsa_ne]
                  have hacc2_ok : ∀ u ∈ addFactUnique (.slotLeSlot sA lhs) (addFactUnique (.sumConstLeSlot sA c lhs) acc),
                      AbsFactSat readable env' u := by
                    intro u hu
                    rcases addFactUnique_mem hu with rfl | hu1
                    · simp only [AbsFactSat, hsa_upd, hl_upd]; dsimp only [AbsFactSat] at hf0_sat; omega
                    · rcases addFactUnique_mem hu1 with rfl | hu2
                      · simp only [AbsFactSat, hsa_upd, hl_upd]; dsimp only [AbsFactSat] at hf0_sat; omega
                      · exact hacc u hu2
                  have aux2 : ∀ (gs : List AbsFact) (acc3 : List AbsFact),
                      (∀ g ∈ gs, AbsFactSat readable env g) →
                      (∀ u ∈ acc3, AbsFactSat readable env' u) →
                      ∀ u ∈ gs.foldl (fun a3 g0 =>
                        match g0 with
                        | .eqSumConst d2 sB c2 =>
                          if d2 == sA && sB != dst then addFactUnique (.sumConstLeSlot sB (c2 + c) lhs) a3
                          else a3
                        | _ => a3) acc3,
                        AbsFactSat readable env' u := by
                    intro gs
                    induction gs with
                    | nil => intro a3 _ ha3 u hu; exact ha3 u hu
                    | cons g0 grest ihg =>
                      intro a3 hgs ha3 u hu
                      simp only [List.foldl_cons] at hu
                      apply ihg _ (fun w hw => hgs w (List.mem_cons_of_mem _ hw)) _ u hu
                      intro w hw
                      cases g0 with
                      | eqSumConst d2 sB c2 =>
                        dsimp only at hw
                        split at hw
                        · rename_i hcond2
                          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond2
                          rcases hcond2 with ⟨rfl, hsb_ne⟩
                          rcases addFactUnique_mem hw with rfl | hwa3
                          · have hg0_sat := hgs (.eqSumConst d2 sB c2) (List.mem_cons_self ..)
                            have hsb_upd : env' sB = env sB := by simp [env', updateSlot, beq_false_of_ne hsb_ne]
                            simp only [AbsFactSat, hsb_upd, hl_upd]
                            dsimp only [AbsFactSat] at hf0_sat hg0_sat
                            omega
                          · exact ha3 w hwa3
                        · exact ha3 w hw
                      | _ => exact ha3 w hw
                  exact aux2 st.facts _ hs.facts_ok hacc2_ok z hzm
                · exact hacc z hzm
              | _ => exact hacc z hzm
          exact hfold_ok st.facts _ hs.facts_ok hf2_ok f hf
      | _ => cases hf
    · exact hst1.guardFalse_ok g hgm hz f hf

private theorem readLoadWidth_range (mem : Mem) (addr : BitVec 64) (w : LoadWidth) :
    match w with
    | .u8 => (readLoadWidth mem addr w).toNat ≤ 255
    | .u16 => (readLoadWidth mem addr w).toNat ≤ 65535
    | .u32 => (readLoadWidth mem addr w).toNat ≤ 4294967295
    | .u64 => True := by
  cases w with
  | u8 =>
    simp only [readLoadWidth, BitVec.zeroExtend, BitVec.toNat_setWidth]
    have hlt := (readU8Bv mem addr).isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  | u16 =>
    simp only [readLoadWidth, BitVec.zeroExtend, BitVec.toNat_setWidth]
    have hlt := (readU16 mem addr).isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  | u32 =>
    simp only [readLoadWidth, BitVec.zeroExtend, BitVec.toNat_setWidth]
    have hlt := (readU32 mem addr).isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  | u64 => trivial

private theorem checkStmtSafe_sound
    {pre : EntryExtentPre} {linkTable : List LinkEntry}
    {a0 a1 a2 a3 : BitVec 64} {initMem : Mem} {readable writable : List MemRange}
    (hpre : EntryPreSatRaw pre a0 a1 a2 a3 initMem readable writable) :
    ∀ (stmt : ScalarCallStmt) (st st' : AbsState) (env : SlotEnv) (mem : Mem),
      checkStmtSafe pre linkTable stmt st = some st' →
      AbsStateSat pre a0 a1 a2 a3 initMem readable env mem st →
      StmtSafe linkTable readable writable stmt env mem ∧
      let res := evalScalarCallStmt linkTable stmt env mem
      AbsStateSat pre a0 a1 a2 a3 initMem readable res.1 res.2 st' := by
  intro stmt
  induction stmt with
  | nop =>
    intro st st' env mem hchk hs
    simp only [checkStmtSafe, Option.some.injEq] at hchk; subst hchk
    exact ⟨trivial, hs⟩
  | setConst dst imm =>
    intro st st' env mem hchk hs
    simp only [checkStmtSafe, Option.some.injEq] at hchk; subst hchk
    exact ⟨trivial, setAbsSlotVal_sat hs rfl⟩
  | copy dst src =>
    intro st st' env mem hchk hs
    simp only [checkStmtSafe, Option.some.injEq] at hchk; subst hchk
    refine ⟨trivial, ?_⟩
    have hv_sat : AbsValSat pre a0 a1 a2 a3 mem (updateSlot env dst (env src))
        (if absValMentions dst (getAbsSlot st src) then .top else getAbsSlot st src) (env src) := by
      cases hm : absValMentions dst (getAbsSlot st src) with
      | true => simp [AbsValSat]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact absValSat_update_unmentioned hm (getAbsSlot_sat hs src)
    have hst1 := setAbsSlotVal_sat (nv := env src) hs hv_sat
    split
    · rename_i hne
      apply addFacts_sat hst1
      intro f hf; simp only [List.mem_singleton] at hf; subst hf
      simp only [AbsFactSat, updateSlot, beq_self_eq_true, ↓reduceIte, beq_false_of_ne (Ne.symm (bne_iff_ne.mp hne))]
      rfl
    · exact hst1
  | binOp op dst lhs rhs =>
    intro st st' env mem hchk hs
    simp only [checkStmtSafe, Option.some.injEq] at hchk; subst hchk
    exact ⟨trivial, evalBinOpAbs_sat hpre hs⟩
  | load w dst base idx =>
    intro st st' env mem hchk hs
    simp only [checkStmtSafe] at hchk
    split at hchk
    · rename_i hld_ok
      simp only [Option.some.injEq] at hchk; subst hchk
      have hsafe := checkLoadSafe_sat hpre hs hld_ok
      refine ⟨hsafe, ?_⟩
      let nv := readLoadWidth mem (env base + env idx) w
      let env' := updateSlot env dst nv
      cases w with
      | u8 =>
        exact addFacts_sat (setAbsSlotVal_sat hs ⟨Nat.zero_le _, readLoadWidth_range mem _ .u8⟩) (fun _ h => by cases h)
      | u16 =>
        exact addFacts_sat (setAbsSlotVal_sat hs ⟨Nat.zero_le _, readLoadWidth_range mem _ .u16⟩) (fun _ h => by cases h)
      | u32 =>
        exact addFacts_sat (setAbsSlotVal_sat hs ⟨Nat.zero_le _, readLoadWidth_range mem _ .u32⟩) (fun _ h => by cases h)
      | u64 =>
        simp only [evalScalarCallStmt]
        cases hbv : getAbsSlot st base with
        | tableEntryPtr tblIdx =>
          cases hic : getConstNat st idx with
          | none =>
            exact addFacts_sat (setAbsSlotVal_sat (av := .top) hs trivial) (fun _ h => by cases h)
          | some off =>
            cases hmc : st.memClean with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact addFacts_sat (setAbsSlotVal_sat (av := .top) hs trivial) (fun _ h => by cases h)
            | true =>
              cases ht : pre.readableTables[tblIdx]? with
              | none =>
                simp only [ht, ↓reduceIte]
                exact addFacts_sat (setAbsSlotVal_sat (av := .top) hs trivial) (fun _ h => by cases h)
              | some t =>
                simp only [ht, ↓reduceIte]
                have hmem_eq : mem = initMem := hs.memClean_ok hmc
                have hb_sat := getAbsSlot_sat hs base; rw [hbv] at hb_sat
                rcases hb_sat with ⟨t', idxV, ht', hidxV_le, hbase_eq⟩
                rw [ht] at ht'; injection ht' with hteq; subst hteq
                have hidx_eq := (getConstNat_sat hs hic).2
                by_cases hlcond : (t.indirLenOff == some off && base != dst) = true
                · simp only [hlcond, ↓reduceIte]
                  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hlcond
                  rcases hlcond with ⟨hlOff, hbd_ne⟩
                  have hav : AbsValSat pre a0 a1 a2 a3 mem env' (.tableIndirLen tblIdx base) nv := by
                    refine ⟨t, off, ht, hlOff, ?_⟩
                    simp only [nv, readLoadWidth, env', updateSlot, beq_false_of_ne hbd_ne, Bool.false_eq_true, ↓reduceIte, hidx_eq]
                  exact addFacts_sat (setAbsSlotVal_sat hs hav) (fun _ h => by cases h)
                · rw [ite_eq_right (fun h => absurd h hlcond)]
                  by_cases hpcond : (t.indirPtrOff == some off && base != dst) = true
                  · simp only [hpcond, ↓reduceIte]
                    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hpcond
                    rcases hpcond with ⟨hpOff, hbd_ne⟩
                    have htsat := hpre.2.2.2.1 t (List.mem_of_getElem? ht)
                    have hst1 := setAbsSlotVal_sat (dst := dst) (nv := nv) (av := .top) hs trivial
                    apply addFacts_sat hst1
                    -- Every derived fact is `.spanSlot dst s` where `env s = readU64 initMem (env base + lOff)` and `< 2^62`
                    have hfold_ok : ∀ (ps : List (Nat × AbsVal)) (acc : List AbsFact),
                        (∀ p ∈ ps, AbsValSat pre a0 a1 a2 a3 mem env p.2 (env p.1)) →
                        (∀ f ∈ acc, AbsFactSat readable env' f) →
                        ∀ f ∈ ps.foldl (fun acc p =>
                          match p.2 with
                          | .tableIndirLen t2 eS =>
                            if t2 == tblIdx && eS == base && p.1 != dst then
                              let acc1 := match getUpperBound st p.1 with
                                | some hi => if hi < 2 ^ 62 then addFactUnique (.spanSlot dst p.1) acc else acc
                                | none => acc
                              st.facts.foldl (fun acc2 f =>
                                match f with
                                | .eqSlot a b =>
                                  let other := if a == p.1 then some b else if b == p.1 then some a else none
                                  match other with
                                  | some oS =>
                                    if oS != dst then
                                      match getUpperBound st oS with
                                      | some hi => if hi < 2 ^ 62 then addFactUnique (.spanSlot dst oS) acc2 else acc2
                                      | none => acc2
                                    else acc2
                                  | none => acc2
                                | _ => acc2) acc1
                            else acc
                          | _ => acc) acc,
                        AbsFactSat readable env' f := by
                      intro ps
                      induction ps with
                      | nil => intro acc _ hacc f hf; exact hacc f hf
                      | cons p rest ih =>
                        intro acc hps hacc f hf
                        simp only [List.foldl_cons] at hf
                        apply ih _ (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _ f hf
                        intro y hy
                        cases hpv2 : p.2 with
                        | tableIndirLen t2 eS =>
                          rw [hpv2] at hy
                          dsimp only at hy
                          split at hy
                          · rename_i hc1
                            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc1
                            rcases hc1 with ⟨⟨rfl, rfl⟩, hp_ne⟩
                            have hp_sat := hps p (List.mem_cons_self ..); rw [hpv2] at hp_sat
                            rcases hp_sat with ⟨t'', lOff, ht'', hlOff, hlen_eq⟩
                            rw [ht] at ht''; injection ht'' with hteq''; subst hteq''
                            have hindir := htsat.2.2.2.2
                            rw [hpOff, hlOff] at hindir
                            have hspan_p : (env p.1).toNat < 2 ^ 62 → spanInRanges nv (env p.1) readable := by
                              intro hlt
                              have hsp := hindir idxV hidxV_le
                              have hptr_eq : nv = readU64 initMem (argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idxV * 2 ^ t.strideShift) + BitVec.ofNat 64 off) := by
                                simp only [nv, readLoadWidth, hmem_eq, hbase_eq, hidx_eq]
                              have hl_eq : env p.1 = readU64 initMem (argAt4 a0 a1 a2 a3 t.baseArgIdx + BitVec.ofNat 64 (idxV * 2 ^ t.strideShift) + BitVec.ofNat 64 lOff) := by
                                rw [hlen_eq, hmem_eq, hbase_eq]
                              rw [hptr_eq, hl_eq]
                              exact hsp (by rw [← hl_eq]; exact hlt)
                            have hacc1_ok : ∀ z ∈ (match getUpperBound st p.1 with
                                | some hi => if hi < 2 ^ 62 then addFactUnique (.spanSlot dst p.1) acc else acc
                                | none => acc), AbsFactSat readable env' z := by
                              cases hub : getUpperBound st p.1 with
                              | none => exact hacc
                              | some hi =>
                                dsimp only
                                by_cases hhi_lt : hi < 2 ^ 62
                                · simp only [hhi_lt, ↓reduceIte]
                                  intro z hz
                                  rcases addFactUnique_mem hz with rfl | hza
                                  · have hle := getUpperBound_sat hs hub
                                    simp only [AbsFactSat, env', updateSlot, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hp_ne]
                                    exact hspan_p (by omega)
                                  · exact hacc z hza
                                · simp only [hhi_lt, ↓reduceIte]
                                  exact hacc
                            have hfold2 : ∀ (gs : List AbsFact) (acc2 : List AbsFact),
                                (∀ g ∈ gs, AbsFactSat readable env g) →
                                (∀ z ∈ acc2, AbsFactSat readable env' z) →
                                ∀ z ∈ gs.foldl (fun a2 g =>
                                  match g with
                                  | .eqSlot a b =>
                                    let other := if a == p.1 then some b else if b == p.1 then some a else none
                                    match other with
                                    | some oS =>
                                      if oS != dst then
                                        match getUpperBound st oS with
                                        | some hi => if hi < 2 ^ 62 then addFactUnique (.spanSlot dst oS) a2 else a2
                                        | none => a2
                                      else a2
                                    | none => a2
                                  | _ => a2) acc2,
                                  AbsFactSat readable env' z := by
                              intro gs
                              induction gs with
                              | nil => intro a2 _ ha2 z hz; exact ha2 z hz
                              | cons g0 grest ihg =>
                                intro a2 hgs ha2 z hz
                                simp only [List.foldl_cons] at hz
                                apply ihg _ (fun w hw => hgs w (List.mem_cons_of_mem _ hw)) _ z hz
                                intro w hw
                                cases g0 with
                                | eqSlot a b =>
                                  have hg0 := hgs (.eqSlot a b) (List.mem_cons_self ..)
                                  dsimp only at hw
                                  by_cases ha : a = p.1
                                  · subst ha
                                    simp only [beq_self_eq_true, ↓reduceIte] at hw
                                    split at hw
                                    · rename_i hb_ne
                                      cases hub : getUpperBound st b with
                                      | none => rw [hub] at hw; exact ha2 w hw
                                      | some hi =>
                                        rw [hub] at hw; dsimp only at hw
                                        split at hw
                                        · rename_i hhi_lt
                                          rcases addFactUnique_mem hw with rfl | hwa2
                                          · have hle := getUpperBound_sat hs hub
                                            simp only [AbsFactSat, env', updateSlot, beq_self_eq_true, ↓reduceIte,
                                              beq_false_of_ne (bne_iff_ne.mp hb_ne)]
                                            rw [← hg0]; exact hspan_p (by rw [hg0]; omega)
                                          · exact ha2 w hwa2
                                        · exact ha2 w hw
                                    · exact ha2 w hw
                                  · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte] at hw
                                    by_cases hb : b = p.1
                                    · subst hb
                                      simp only [beq_self_eq_true, ↓reduceIte] at hw
                                      split at hw
                                      · rename_i ha_ne
                                        cases hub : getUpperBound st a with
                                        | none => rw [hub] at hw; exact ha2 w hw
                                        | some hi =>
                                          rw [hub] at hw; dsimp only at hw
                                          split at hw
                                          · rename_i hhi_lt
                                            rcases addFactUnique_mem hw with rfl | hwa2
                                            · have hle := getUpperBound_sat hs hub
                                              simp only [AbsFactSat, env', updateSlot, beq_self_eq_true, ↓reduceIte,
                                                beq_false_of_ne (bne_iff_ne.mp ha_ne)]
                                              rw [hg0]; exact hspan_p (by rw [← hg0]; omega)
                                            · exact ha2 w hwa2
                                          · exact ha2 w hw
                                      · exact ha2 w hw
                                    · simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte] at hw
                                      exact ha2 w hw
                                | _ => exact ha2 w hw
                            exact hfold2 st.facts _ hs.facts_ok hacc1_ok y hy
                          · exact hacc y hy
                        | _ => rw [hpv2] at hy; exact hacc y hy
                    exact hfold_ok st.slots [] hs.slots_ok (fun _ h => by cases h)
                  · rw [ite_eq_right (fun h => absurd h hpcond)]
                    exact addFacts_sat (setAbsSlotVal_sat (av := .top) hs trivial) (fun _ h => by cases h)
        | _ =>
          exact addFacts_sat (setAbsSlotVal_sat (av := .top) hs trivial) (fun _ h => by cases h)
    · cases hchk
  | call dst calleeIdx cHash args =>
    intro st st' env mem hchk hs
    simp only [checkStmtSafe] at hchk
    cases hget : linkTable[calleeIdx]? with
    | none => rw [hget] at hchk; simp at hchk
    | some e =>
      rw [hget] at hchk; dsimp only at hchk
      cases hep : e.contract.entryPre with
      | none => rw [hep] at hchk; simp at hchk
      | some cpre =>
        rw [hep] at hchk; dsimp only at hchk
        split at hchk
        · rename_i hcall_ok
          simp only [Bool.and_eq_true, beq_iff_eq] at hcall_ok
          have hpre_c : EntryPreSatRaw cpre (evalArgAt env args 0) (evalArgAt env args 1)
              (evalArgAt env args 2) (evalArgAt env args 3) mem readable writable :=
            checkCallPre_sat hpre hs hcall_ok.2
          have hprecond := e.contract.entryPre_sound cpre _ _ _ _ mem readable writable hep hpre_c
          refine ⟨⟨e, hget, hprecond⟩, ?_⟩
          simp only [evalScalarCallStmt, hget]
          split at hchk
          · rename_i hro
            simp only [Option.some.injEq] at hchk; subst hchk
            have hmem_same := e.contract.readOnly_sound hro (evalArgAt env args 0) (evalArgAt env args 1)
              (evalArgAt env args 2) (evalArgAt env args 3) mem
            rw [hmem_same]
            exact setAbsSlotVal_sat hs trivial
          · simp only [Option.some.injEq] at hchk; subst hchk
            have hst1 := setAbsSlotVal_sat (dst := dst) (nv := e.contract.specRet (evalArgAt env args 0)
              (evalArgAt env args 1) (evalArgAt env args 2) (evalArgAt env args 3) mem) (av := .top) hs trivial
            refine ⟨fun h => Bool.noConfusion h, ?_, hst1.facts_ok, hst1.guardTrue_ok, hst1.guardFalse_ok⟩
            intro p hp
            rcases List.mem_filter.mp hp with ⟨hpm, hnf⟩
            have hps := hst1.slots_ok p hpm
            cases hp2 : p.2 with
            | tableIndirLen _ _ => rw [hp2] at hnf; simp at hnf
            | top | constVal _ | entryArg _ | range _ _ | ptrPlusConst _ _ | ptrPlusSlot _ _ | tableIdx _ | tableByteOff _ | tableEntryPtr _ =>
              rw [hp2] at hps; exact hps
        · cases hchk
  | ifNz cond t e iht ihe =>
    intro st st' env mem hchk hs
    simp only [checkStmtSafe] at hchk
    cases ht : checkStmtSafe pre linkTable t (addFacts st (getGuardFacts st.guardTrue cond)) with
    | none => rw [ht] at hchk; simp at hchk
    | some stT1 =>
      rw [ht] at hchk; dsimp only at hchk
      cases he : checkStmtSafe pre linkTable e (addFacts (setAbsSlotVal st cond (.constVal 0#64)) (getGuardFacts st.guardFalse cond)) with
      | none => rw [he] at hchk; simp at hchk
      | some stE1 =>
        rw [he] at hchk; simp only [Option.some.injEq] at hchk; subst hchk
        by_cases hnz : (env cond != 0#64) = true
        · have hne0 : env cond ≠ 0#64 := bne_iff_ne.mp hnz
          have hsT0 : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem (addFacts st (getGuardFacts st.guardTrue cond)) :=
            addFacts_sat hs (fun f hf => getGuardTrue_sat hs hne0 hf)
          rcases iht _ stT1 env mem ht hsT0 with ⟨hsafeT, hsT1⟩
          refine ⟨by simp [StmtSafe, hnz, hsafeT], ?_⟩
          simp only [evalScalarCallStmt, hnz, ↓reduceIte]
          exact joinAbsState_sat_left hsT1
        · have hnz_f : (env cond != 0#64) = false := by cases h : (env cond != 0#64) <;> simp_all
          have hz0 : env cond = 0#64 := by
            cases h : (env cond == 0#64)
            · exfalso; apply hnz; simp [bne, h]
            · exact eq_of_beq h
          have hupd_eq : updateSlot env cond 0#64 = env := by
            funext k; by_cases hk : k = cond
            · subst hk; simp [updateSlot, hz0]
            · simp [updateSlot, beq_false_of_ne hk]
          have hsE0' : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem (setAbsSlotVal st cond (.constVal 0#64)) := by
            rw [← hupd_eq]; exact setAbsSlotVal_sat (nv := 0#64) hs rfl
          have hsE0 : AbsStateSat pre a0 a1 a2 a3 initMem readable env mem
              (addFacts (setAbsSlotVal st cond (.constVal 0#64)) (getGuardFacts st.guardFalse cond)) :=
            addFacts_sat hsE0' (fun f hf => getGuardFalse_sat hs hz0 hf)
          rcases ihe _ stE1 env mem he hsE0 with ⟨hsafeE, hsE1⟩
          refine ⟨by simp [StmtSafe, hnz_f, hsafeE], ?_⟩
          simp only [evalScalarCallStmt, hnz_f, Bool.false_eq_true, ↓reduceIte]
          exact joinAbsState_sat_right hsE1
  | forLoop countSlot iterSlot body ihb =>
    intro st st' env mem hchk hs
    unfold checkStmtSafe at hchk
    dsimp only at hchk
    cases hub : getUpperBound st countSlot with
    | none => rw [hub] at hchk; simp at hchk
    | some hi =>
      rw [hub] at hchk; dsimp only at hchk
      split at hchk
      · rename_i hconds
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hconds
        rcases hconds with ⟨⟨⟨hcnt_ok, hci_ne⟩, hnw_cnt⟩, hnw_iter⟩
        have hcnt_lt : (env countSlot).toNat < 2 ^ 62 := Nat.lt_of_le_of_lt (getUpperBound_sat hs hub) hcnt_ok
        cases hb : checkStmtSafe pre linkTable body (widenForLoop st iterSlot body) with
        | none => rw [hb] at hchk; simp at hchk
        | some stAfter =>
          rw [hb] at hchk; dsimp only at hchk
          split at hchk
          · rename_i hsub
            simp only [Option.some.injEq] at hchk; subst hchk
            let stInv := widenForLoop st iterSlot body
            let stepEval := fun (i : BitVec 64) (e : SlotEnv) (m : Mem) =>
              let (e1, m1) := evalScalarCallStmt linkTable body e m
              (updateSlot e1 iterSlot (i + 1#64), m1)
            let stepSafe := fun (_ : BitVec 64) (e : SlotEnv) (m : Mem) =>
              StmtSafe linkTable readable writable body e m
            have hinv0 : AbsStateSat pre a0 a1 a2 a3 initMem readable (updateSlot env iterSlot 0#64) mem stInv :=
              widenForLoop_sat hs
            have hiter_loop : ∀ (rem base : Nat) (e : SlotEnv) (m : Mem),
                AbsStateSat pre a0 a1 a2 a3 initMem readable e m stInv →
                ForIterSafe stepEval stepSafe base rem e m ∧
                let r := evalForIter stepEval base rem e m
                AbsStateSat pre a0 a1 a2 a3 initMem readable r.1 r.2 stInv := by
              intro rem
              induction rem with
              | zero => intro _ e m hse; exact ⟨trivial, hse⟩
              | succ k ihk =>
                intro base e m hse
                rcases ihb stInv stAfter e m hb hse with ⟨hsafeB, hsAfter⟩
                have hsInv1 := absSubsumes_sat hsAfter hsub
                -- Updating `iterSlot` preserves `stInv` because `widenForLoop` never mentions `iterSlot`!
                have hsInvNext : AbsStateSat pre a0 a1 a2 a3 initMem readable
                    (updateSlot (evalScalarCallStmt linkTable body e m).1 iterSlot (BitVec.ofNat 64 base + 1#64))
                    (evalScalarCallStmt linkTable body e m).2 stInv := by
                  have hsame_inv : widenForLoop stInv iterSlot body = stInv := by
                    simp only [stInv, widenForLoop, List.filter_filter, Bool.and_self]
                  rw [← hsame_inv]
                  exact widenForLoop_sat hsInv1
                rcases ihk (base + 1) _ _ hsInvNext with ⟨hrestSafe, hrestSat⟩
                exact ⟨⟨hsafeB, hrestSafe⟩, hrestSat⟩
            rcases hiter_loop (env countSlot).toNat 0 (updateSlot env iterSlot 0#64) mem hinv0 with ⟨hfs, hsatEnd⟩
            exact ⟨⟨hcnt_lt, hfs⟩, hsatEnd⟩
          · cases hchk
      · cases hchk
  | pair s1 s2 ih1 ih2 =>
    intro st st' env mem hchk hs
    simp only [checkStmtSafe] at hchk
    cases h1 : checkStmtSafe pre linkTable s1 st with
    | none => rw [h1] at hchk; simp at hchk
    | some st1 =>
      rw [h1] at hchk
      rcases ih1 st st1 env mem h1 hs with ⟨hsafe1, hs1⟩
      rcases ih2 st1 st' _ _ hchk hs1 with ⟨hsafe2, hs2⟩
      exact ⟨⟨hsafe1, hsafe2⟩, hs2⟩

private theorem initAbsState_sat
    {pre : EntryExtentPre} {a0 a1 a2 a3 : BitVec 64} {mem : Mem} {readable writable : List MemRange}
    (hpre : EntryPreSatRaw pre a0 a1 a2 a3 mem readable writable) :
    AbsStateSat pre a0 a1 a2 a3 mem readable (initSlotEnv a0 a1 a2 a3) mem (initAbsState pre) := by
  have hslot_lt4 : ∀ i : Nat, i < 4 → initSlotEnv a0 a1 a2 a3 i = argAt4 a0 a1 a2 a3 i := by
    intro i hi; match i with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
  unfold initAbsState
  refine ⟨fun _ => rfl, ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> rfl
  · -- `f3` is foldl over `argBounds`, `readableSlices`, `readableConst`
    have hf1 : ∀ (ps : List (Nat × Nat)) (acc : List AbsFact),
        (∀ p ∈ ps, p.2 < 2 ^ 62 ∧ spanInRanges (argAt4 a0 a1 a2 a3 p.1) (BitVec.ofNat 64 p.2) readable) →
        (∀ f ∈ acc, AbsFactSat readable (initSlotEnv a0 a1 a2 a3) f) →
        ∀ f ∈ ps.foldl (fun acc p => if p.1 < 4 then addFactUnique (.spanConst p.1 p.2) acc else acc) acc,
          AbsFactSat readable (initSlotEnv a0 a1 a2 a3) f := by
      intro ps; induction ps with
      | nil => intro acc _ ha f hf; exact ha f hf
      | cons p rest ih =>
        intro acc hps ha f hf; simp only [List.foldl_cons] at hf
        apply ih _ (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _ f hf
        intro y hy; split at hy
        · rename_i hlt
          rcases addFactUnique_mem hy with rfl | hya
          · simp only [AbsFactSat, hslot_lt4 p.1 hlt]; exact hps p (List.mem_cons_self ..)
          · exact ha y hya
        · exact ha y hy
    have hf2 : ∀ (ss : List (Nat × Nat × Nat)) (acc : List AbsFact),
        (∀ s ∈ ss, s.2.2 < 2 ^ 62 ∧ (argAt4 a0 a1 a2 a3 s.2.1).toNat ≤ s.2.2 ∧
          spanInRanges (argAt4 a0 a1 a2 a3 s.1) (argAt4 a0 a1 a2 a3 s.2.1) readable) →
        (∀ f ∈ acc, AbsFactSat readable (initSlotEnv a0 a1 a2 a3) f) →
        ∀ f ∈ ss.foldl (fun acc s => if s.1 < 4 && s.2.1 < 4 then
            addFactUnique (.spanSlot s.1 s.2.1) (addFactUnique (.slotLeConst s.2.1 s.2.2) acc) else acc) acc,
          AbsFactSat readable (initSlotEnv a0 a1 a2 a3) f := by
      intro ss; induction ss with
      | nil => intro acc _ ha f hf; exact ha f hf
      | cons s rest ih =>
        intro acc hss ha f hf; simp only [List.foldl_cons] at hf
        apply ih _ (fun q hq => hss q (List.mem_cons_of_mem _ hq)) _ f hf
        intro y hy; split at hy
        · rename_i hlt
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
          have hs0 := hss s (List.mem_cons_self ..)
          rcases addFactUnique_mem hy with rfl | hy1
          · simp only [AbsFactSat, hslot_lt4 s.1 hlt.1, hslot_lt4 s.2.1 hlt.2]; exact hs0.2.2
          · rcases addFactUnique_mem hy1 with rfl | hy2
            · simp only [AbsFactSat, hslot_lt4 s.2.1 hlt.2]; exact hs0.2.1
            · exact ha y hy2
        · exact ha y hy
    have hf3 : ∀ (bs : List (Nat × Nat × Nat)) (acc : List AbsFact),
        (∀ b ∈ bs, b.2.1 ≤ (argAt4 a0 a1 a2 a3 b.1).toNat ∧ (argAt4 a0 a1 a2 a3 b.1).toNat ≤ b.2.2) →
        (∀ f ∈ acc, AbsFactSat readable (initSlotEnv a0 a1 a2 a3) f) →
        ∀ f ∈ bs.foldl (fun acc b => if b.1 < 4 then
            addFactUnique (.constLe b.2.1 b.1) (addFactUnique (.slotLeConst b.1 b.2.2) acc) else acc) acc,
          AbsFactSat readable (initSlotEnv a0 a1 a2 a3) f := by
      intro bs; induction bs with
      | nil => intro acc _ ha f hf; exact ha f hf
      | cons b rest ih =>
        intro acc hbs ha f hf; simp only [List.foldl_cons] at hf
        apply ih _ (fun q hq => hbs q (List.mem_cons_of_mem _ hq)) _ f hf
        intro y hy; split at hy
        · rename_i hlt
          have hb0 := hbs b (List.mem_cons_self ..)
          rcases addFactUnique_mem hy with rfl | hy1
          · simp only [AbsFactSat, hslot_lt4 b.1 hlt]; exact hb0.1
          · rcases addFactUnique_mem hy1 with rfl | hy2
            · simp only [AbsFactSat, hslot_lt4 b.1 hlt]; exact hb0.2
            · exact ha y hy2
        · exact ha y hy
    exact hf3 pre.argBounds _ hpre.2.2.2.2
      (hf2 pre.readableSlices _ hpre.2.2.1
        (hf1 pre.readableConst [] hpre.1 (fun _ h => by cases h)))

theorem checkProgSafe_sound_raw
    (prog : ScalarCallProg) (linkTable : List LinkEntry) (pre : EntryExtentPre)
    (hchk : checkProgSafe prog linkTable pre = true)
    (a0 a1 a2 a3 : BitVec 64) (mem : Mem) (readable writable : List MemRange)
    (hpre : EntryPreSatRaw pre a0 a1 a2 a3 mem readable writable) :
    ProgSafe prog linkTable a0 a1 a2 a3 mem readable writable := by
  unfold checkProgSafe at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨hdef, hstmt⟩
  refine ⟨hdef, ?_⟩
  cases h : checkStmtSafe pre linkTable prog.body (initAbsState pre) with
  | none => rw [h] at hstmt; simp at hstmt
  | some st' =>
    exact (checkStmtSafe_sound hpre prog.body (initAbsState pre) st'
      (initSlotEnv a0 a1 a2 a3) mem h (initAbsState_sat hpre)).1

/-- **Reflective Safety Soundness Theorem (`checkProgSafe_sound`)**:
If `checkProgSafe prog linkTable pre = true` (discharged by `rfl`!), then EVERY ABI initial state
satisfying `EntryPreSat pre init writable` automatically satisfies `ProgSafe`! -/
theorem checkProgSafe_sound
    (prog : ScalarCallProg) (linkTable : List LinkEntry) (pre : EntryExtentPre)
    (hchk : checkProgSafe prog linkTable pre = true)
    (init : MemAbiInitState) (writable : List MemRange)
    (hpre : EntryPreSat pre init writable) :
    ProgSafe prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable :=
  checkProgSafe_sound_raw prog linkTable pre hchk init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable hpre

/-! ============================================================================
    SECTION 5D: Multi-Level Compositional Closure (`caller_to_callee_contract`)
    ============================================================================ -/

/-- Syntactic check that `stmt` only reads argument slots `< arity` (or local slots `≥ 4`). -/
def stmtUsesOnlyArgs (arity : Nat) : ScalarCallStmt → Bool
  | .nop => true
  | .setConst _ _ => true
  | .copy _ src => (src < arity) || (4 ≤ src)
  | .binOp _ _ lhs rhs => ((lhs < arity) || (4 ≤ lhs)) && ((rhs < arity) || (4 ≤ rhs))
  | .load _ _ base idx => ((base < arity) || (4 ≤ base)) && ((idx < arity) || (4 ≤ idx))
  | .call _ _ _ args => args.all (fun s => (s < arity) || (4 ≤ s))
  | .ifNz cond t e => ((cond < arity) || (4 ≤ cond)) && stmtUsesOnlyArgs arity t && stmtUsesOnlyArgs arity e
  | .forLoop cnt iter b => ((cnt < arity) || (4 ≤ cnt)) && ((iter < arity) || (4 ≤ iter)) && stmtUsesOnlyArgs arity b
  | .pair s1 s2 => stmtUsesOnlyArgs arity s1 && stmtUsesOnlyArgs arity s2

def preUsesOnlyArgs (arity : Nat) (pre : EntryExtentPre) : Bool :=
  pre.readableConst.all (fun p => p.1 < arity) &&
  pre.writableConst.all (fun p => p.1 < arity) &&
  pre.readableSlices.all (fun s => s.1 < arity && s.2.1 < arity) &&
  pre.readableTables.all (fun t => t.baseArgIdx < arity && t.maskArgIdx < arity) &&
  pre.argBounds.all (fun b => b.1 < arity)

/-- Decidable check that a `ScalarCallProg` and its `EntryExtentPre` depend only on the first
`arity ≤ 4` System V AMD64 arguments (discharging `CalleeContract.arity_ok` by `rfl`!). -/
def arityOkB (arity : Nat) (prog : ScalarCallProg) (pre : EntryExtentPre) : Bool :=
  (arity ≤ 4) &&
  ((prog.retSlot < arity) || (4 ≤ prog.retSlot)) &&
  stmtUsesOnlyArgs arity prog.body &&
  preUsesOnlyArgs arity pre

private theorem argAt4_agree {arity : Nat} {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64}
    (h0 : 0 < arity → a0 = b0) (h1 : 1 < arity → a1 = b1)
    (h2 : 2 < arity → a2 = b2) (h3 : 3 < arity → a3 = b3)
    {i : Nat} (hi : i < arity) :
    argAt4 a0 a1 a2 a3 i = argAt4 b0 b1 b2 b3 i := by
  match i with
  | 0 => exact h0 hi
  | 1 => exact h1 hi
  | 2 => exact h2 hi
  | 3 => exact h3 hi
  | _ + 4 => rfl

private theorem preUsesOnlyArgs_iff {arity : Nat} {pre : EntryExtentPre}
    {a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64} {mem : Mem} {r w : List MemRange}
    (hp : preUsesOnlyArgs arity pre = true)
    (h0 : 0 < arity → a0 = b0) (h1 : 1 < arity → a1 = b1)
    (h2 : 2 < arity → a2 = b2) (h3 : 3 < arity → a3 = b3) :
    EntryPreSatRaw pre a0 a1 a2 a3 mem r w ↔ EntryPreSatRaw pre b0 b1 b2 b3 mem r w := by
  unfold preUsesOnlyArgs at hp
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
  rcases hp with ⟨⟨⟨⟨hrc, hwc⟩, hsl⟩, htbl⟩, hab⟩
  have ha := fun {i} (hi : i < arity) => argAt4_agree h0 h1 h2 h3 hi
  unfold EntryPreSatRaw TableExtentSat
  constructor
  · rintro ⟨c1, c2, c3, c4, c5⟩
    refine ⟨fun p h => by rw [← ha (hrc p h)]; exact c1 p h,
            fun p h => by rw [← ha (hwc p h)]; exact c2 p h,
            fun s h => by rw [← ha (hsl s h).1, ← ha (hsl s h).2]; exact c3 s h,
            fun t h => by rw [← ha (htbl t h).1, ← ha (htbl t h).2]; exact c4 t h,
            fun b h => by rw [← ha (hab b h)]; exact c5 b h⟩
  · rintro ⟨c1, c2, c3, c4, c5⟩
    refine ⟨fun p h => by rw [ha (hrc p h)]; exact c1 p h,
            fun p h => by rw [ha (hwc p h)]; exact c2 p h,
            fun s h => by rw [ha (hsl s h).1, ha (hsl s h).2]; exact c3 s h,
            fun t h => by rw [ha (htbl t h).1, ha (htbl t h).2]; exact c4 t h,
            fun b h => by rw [ha (hab b h)]; exact c5 b h⟩

private theorem evalScalarCallStmt_agree_on_args (linkTable : List LinkEntry) (arity : Nat) :
    ∀ (stmt : ScalarCallStmt) (envA envB : SlotEnv) (mem : Mem),
      stmtUsesOnlyArgs arity stmt = true →
      (∀ s, (s < arity ∨ 4 ≤ s) → envA s = envB s) →
      let rA := evalScalarCallStmt linkTable stmt envA mem
      let rB := evalScalarCallStmt linkTable stmt envB mem
      (∀ s, (s < arity ∨ 4 ≤ s) → rA.1 s = rB.1 s) ∧ rA.2 = rB.2 := by
  intro stmt
  induction stmt with
  | nop => intro envA envB mem _ hag; exact ⟨hag, rfl⟩
  | setConst dst imm =>
    intro envA envB mem _ hag
    refine ⟨fun s hs => ?_, rfl⟩
    by_cases hsd : s = dst
    · subst hsd; simp [evalScalarCallStmt, updateSlot]
    · simp [evalScalarCallStmt, updateSlot, beq_false_of_ne hsd, hag s hs]
  | copy dst src =>
    intro envA envB mem hu hag
    simp only [stmtUsesOnlyArgs, Bool.or_eq_true, decide_eq_true_eq] at hu
    refine ⟨fun s hs => ?_, rfl⟩
    by_cases hsd : s = dst
    · subst hsd; simp [evalScalarCallStmt, updateSlot, hag src hu]
    · simp [evalScalarCallStmt, updateSlot, beq_false_of_ne hsd, hag s hs]
  | binOp op dst lhs rhs =>
    intro envA envB mem hu hag
    simp only [stmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    refine ⟨fun s hs => ?_, rfl⟩
    by_cases hsd : s = dst
    · subst hsd; simp [evalScalarCallStmt, updateSlot, hag lhs hu.1, hag rhs hu.2]
    · simp [evalScalarCallStmt, updateSlot, beq_false_of_ne hsd, hag s hs]
  | load w dst base idx =>
    intro envA envB mem hu hag
    simp only [stmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    refine ⟨fun s hs => ?_, rfl⟩
    by_cases hsd : s = dst
    · subst hsd; simp [evalScalarCallStmt, updateSlot, hag base hu.1, hag idx hu.2]
    · simp [evalScalarCallStmt, updateSlot, beq_false_of_ne hsd, hag s hs]
  | call dst cIdx cHash args =>
    intro envA envB mem hu hag
    simp only [stmtUsesOnlyArgs, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    have harg_eq : ∀ i, evalArgAt envA args i = evalArgAt envB args i := by
      intro i; unfold evalArgAt
      cases hg : args[i]? with
      | none => rfl
      | some s => exact hag s (hu s (List.mem_of_getElem? hg))
    simp only [evalScalarCallStmt]
    cases linkTable[cIdx]? with
    | none => exact ⟨hag, rfl⟩
    | some e =>
      rw [harg_eq 0, harg_eq 1, harg_eq 2, harg_eq 3]
      refine ⟨fun s hs => ?_, rfl⟩
      by_cases hsd : s = dst
      · subst hsd; simp [updateSlot]
      · simp [updateSlot, beq_false_of_ne hsd, hag s hs]
  | ifNz cond t e iht ihe =>
    intro envA envB mem hu hag
    simp only [stmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    simp only [evalScalarCallStmt, hag cond hu.1.1]
    split
    · exact iht envA envB mem hu.1.2 hag
    · exact ihe envA envB mem hu.2 hag
  | forLoop cnt iter b ihb =>
    intro envA envB mem hu hag
    simp only [stmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    simp only [evalScalarCallStmt, hag cnt hu.1.1]
    have hiter : ∀ (k base : Nat) (eA eB : SlotEnv) (m : Mem),
        (∀ s, (s < arity ∨ 4 ≤ s) → eA s = eB s) →
        let rA := evalForIter (fun i e m => let (e1, m1) := evalScalarCallStmt linkTable b e m; (updateSlot e1 iter (i + 1#64), m1)) base k eA m
        let rB := evalForIter (fun i e m => let (e1, m1) := evalScalarCallStmt linkTable b e m; (updateSlot e1 iter (i + 1#64), m1)) base k eB m
        (∀ s, (s < arity ∨ 4 ≤ s) → rA.1 s = rB.1 s) ∧ rA.2 = rB.2 := by
      intro k
      induction k with
      | zero => intro _ eA eB _ he; exact ⟨he, rfl⟩
      | succ k ihk =>
        intro base eA eB m he
        rcases ihb eA eB m hu.2 he with ⟨hb1, hb2⟩
        simp only [evalForIter]
        rw [hb2]
        apply ihk (base + 1) _ _ _
        intro s hs
        by_cases hsi : s = iter
        · subst hsi; simp [updateSlot]
        · simp [updateSlot, beq_false_of_ne hsi, hb1 s hs]
    apply hiter
    intro s hs
    by_cases hsi : s = iter
    · subst hsi; simp [updateSlot]
    · simp [updateSlot, beq_false_of_ne hsi, hag s hs]
  | pair s1 s2 ih1 ih2 =>
    intro envA envB mem hu hag
    simp only [stmtUsesOnlyArgs, Bool.and_eq_true] at hu
    rcases ih1 envA envB mem hu.1 hag with ⟨h1, hm1⟩
    simp only [evalScalarCallStmt]
    rw [hm1]
    exact ih2 _ _ _ hu.2 h1

private theorem evalStmtInclusiveStepBound_agree_on_args (linkTable : List LinkEntry) (arity : Nat) :
    ∀ (stmt : ScalarCallStmt) (envA envB : SlotEnv) (mem : Mem),
      stmtUsesOnlyArgs arity stmt = true →
      (∀ s, (s < arity ∨ 4 ≤ s) → envA s = envB s) →
      evalStmtInclusiveStepBound linkTable stmt envA mem =
        evalStmtInclusiveStepBound linkTable stmt envB mem := by
  intro stmt
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ =>
    intro _ _ _ _ _; rfl
  | call _ cIdx _ args =>
    intro envA envB mem hu hag
    simp only [stmtUsesOnlyArgs, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    have harg_eq : ∀ i, evalArgAt envA args i = evalArgAt envB args i := by
      intro i; unfold evalArgAt
      cases hg : args[i]? with
      | none => rfl
      | some s => exact hag s (hu s (List.mem_of_getElem? hg))
    simp only [evalStmtInclusiveStepBound]
    cases linkTable[cIdx]? with
    | none => rfl
    | some e => rw [harg_eq 0, harg_eq 1, harg_eq 2, harg_eq 3]
  | ifNz cond t e iht ihe =>
    intro envA envB mem hu hag
    simp only [stmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    simp only [evalStmtInclusiveStepBound, hag cond hu.1.1]
    split
    · rw [iht envA envB mem hu.1.2 hag]
    · rw [ihe envA envB mem hu.2 hag]
  | forLoop cnt iter b ihb =>
    intro envA envB mem hu hag
    simp only [stmtUsesOnlyArgs, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hu
    simp only [evalStmtInclusiveStepBound, hag cnt hu.1.1]
    have hiter : ∀ (k base : Nat) (eA eB : SlotEnv) (m : Mem),
        (∀ s, (s < arity ∨ 4 ≤ s) → eA s = eB s) →
        evalForInclusiveStepBound linkTable iter b (evalStmtInclusiveStepBound linkTable b) base k eA m =
          evalForInclusiveStepBound linkTable iter b (evalStmtInclusiveStepBound linkTable b) base k eB m := by
      intro k
      induction k with
      | zero => intro _ _ _ _ _; rfl
      | succ k ihk =>
        intro base eA eB m he
        have hb_eq := ihb eA eB m hu.2 he
        rcases evalScalarCallStmt_agree_on_args linkTable arity b eA eB m hu.2 he with ⟨hb1, hb2⟩
        simp only [evalForInclusiveStepBound, hb_eq, hb2]
        congr 1
        apply ihk (base + 1) _ _ _
        intro s hs
        by_cases hsi : s = iter
        · subst hsi; simp [updateSlot]
        · simp [updateSlot, beq_false_of_ne hsi, hb1 s hs]
    congr 1
    apply hiter
    intro s hs
    by_cases hsi : s = iter
    · subst hsi; simp [updateSlot]
    · simp [updateSlot, beq_false_of_ne hsi, hag s hs]
  | pair s1 s2 ih1 ih2 =>
    intro envA envB mem hu hag
    simp only [stmtUsesOnlyArgs, Bool.and_eq_true] at hu
    rcases evalScalarCallStmt_agree_on_args linkTable arity s1 envA envB mem hu.1 hag with ⟨h1, hm1⟩
    simp only [evalStmtInclusiveStepBound, ih1 envA envB mem hu.1 hag, hm1, ih2 _ _ _ hu.2 h1]

private theorem evalScalarCallStmt_readOnly (linkTable : List LinkEntry)
    (hro : linkTable.all (fun e => e.contract.readOnly) = true) :
    ∀ (stmt : ScalarCallStmt) (env : SlotEnv) (mem : Mem),
      (evalScalarCallStmt linkTable stmt env mem).2 = mem := by
  intro stmt
  induction stmt with
  | nop | setConst _ _ | copy _ _ | binOp _ _ _ _ | load _ _ _ _ => intro _ _; rfl
  | call _ cIdx _ args =>
    intro env mem
    simp only [evalScalarCallStmt]
    cases hg : linkTable[cIdx]? with
    | none => rfl
    | some e =>
      have hro_e : e.contract.readOnly = true := List.all_eq_true.mp hro e (List.mem_of_getElem? hg)
      exact e.contract.readOnly_sound hro_e _ _ _ _ mem
  | ifNz cond t e iht ihe =>
    intro env mem; simp only [evalScalarCallStmt]; split
    · exact iht env mem
    · exact ihe env mem
  | forLoop cnt iter b ihb =>
    intro env mem; simp only [evalScalarCallStmt]
    have hiter : ∀ (k base : Nat) (e : SlotEnv) (m : Mem),
        (evalForIter (fun i e m => let (e1, m1) := evalScalarCallStmt linkTable b e m; (updateSlot e1 iter (i + 1#64), m1)) base k e m).2 = m := by
      intro k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ihk => intro base e m; simp only [evalForIter, ihb e m]; exact ihk (base + 1) _ m
    exact hiter _ 0 _ mem
  | pair s1 s2 ih1 ih2 =>
    intro env mem; simp only [evalScalarCallStmt, ih1 env mem]; exact ih2 _ mem

/-- Computable exported `CalleeContract` lifted from any certified `ScalarCallProg` + `EntryExtentPre`!
Upper-level callers depend ONLY on this opaque contract (never unfolding `prog` or its callees!),
carrying BOTH `calleeStackBytes := staticStackBound prog linkTable`, non-zero static `calleeFuel`,
and real inclusive `calleeStepBound := inclusiveStepBoundRaw prog linkTable`! -/
def callerToCalleeContract
    (fnHash : String) (arity : Nat)
    (prog : ScalarCallProg) (linkTable : List LinkEntry) (pre : EntryExtentPre)
    (harity : arityOkB arity prog pre = true) : CalleeContract where
  fnHash := fnHash
  arity := arity
  precond := fun a0 a1 a2 a3 mem r w => EntryPreSatRaw pre a0 a1 a2 a3 mem r w
  specRet := fun a0 a1 a2 a3 mem => (evalScalarCallProg prog linkTable a0 a1 a2 a3 mem).1
  specMem := fun a0 a1 a2 a3 mem => (evalScalarCallProg prog linkTable a0 a1 a2 a3 mem).2
  calleeStackBytes := staticStackBound prog linkTable
  calleeFuel := staticCallerFuelFloor prog
  arity_ok := by
    unfold arityOkB at harity
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at harity
    rcases harity with ⟨⟨⟨_, hret⟩, hstmt⟩, hpre⟩
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem r w h0 h1 h2 h3
    have hinit : ∀ s, (s < arity ∨ 4 ≤ s) → initSlotEnv a0 a1 a2 a3 s = initSlotEnv b0 b1 b2 b3 s := by
      intro s hs
      match s with
      | 0 => exact h0 (by omega)
      | 1 => exact h1 (by omega)
      | 2 => exact h2 (by omega)
      | 3 => exact h3 (by omega)
      | _ + 4 => rfl
    have heval := evalScalarCallStmt_agree_on_args linkTable arity prog.body
      (initSlotEnv a0 a1 a2 a3) (initSlotEnv b0 b1 b2 b3) mem hstmt hinit
    exact ⟨preUsesOnlyArgs_iff hpre h0 h1 h2 h3, heval.1 prog.retSlot hret, heval.2⟩
  entryPre := some pre
  entryPre_sound := fun _ _ _ _ _ _ _ _ heq hsat => by injection heq with h; subst h; exact hsat
  readOnly := linkTable.all (fun e => e.contract.readOnly)
  readOnly_sound := fun hro a0 a1 a2 a3 mem =>
    evalScalarCallStmt_readOnly linkTable hro prog.body (initSlotEnv a0 a1 a2 a3) mem
  calleeStepBound := fun a0 a1 a2 a3 mem => inclusiveStepBoundRaw prog linkTable a0 a1 a2 a3 mem
  calleeStepBound_arity_ok := by
    unfold arityOkB at harity
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at harity
    rcases harity with ⟨⟨⟨_, _⟩, hstmt⟩, _⟩
    intro a0 a1 a2 a3 b0 b1 b2 b3 mem h0 h1 h2 h3
    have hinit : ∀ s, (s < arity ∨ 4 ≤ s) → initSlotEnv a0 a1 a2 a3 s = initSlotEnv b0 b1 b2 b3 s := by
      intro s hs
      match s with
      | 0 => exact h0 (by omega)
      | 1 => exact h1 (by omega)
      | 2 => exact h2 (by omega)
      | 3 => exact h3 (by omega)
      | _ + 4 => rfl
    simp only [inclusiveStepBoundRaw]
    rw [evalStmtInclusiveStepBound_agree_on_args linkTable arity prog.body
      (initSlotEnv a0 a1 a2 a3) (initSlotEnv b0 b1 b2 b3) mem hstmt hinit]

/-- Any lifted caller contract preserves memory outside `writable` whenever its own callees do! -/
theorem callerToCalleeContract_frame_preserving
    (fnHash : String) (arity : Nat)
    (prog : ScalarCallProg) (callees : List LinkedCallee) (pre : EntryExtentPre)
    (harity : arityOkB arity prog pre = true)
    (hsafe : checkProgSafe prog (callees.map LinkedCallee.toLinkEntry) pre = true)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract) :
    CalleeFramePreserving
      (callerToCalleeContract fnHash arity prog (callees.map LinkedCallee.toLinkEntry) pre harity) := by
  intro a0 a1 a2 a3 mem readable writable hpre
  have hps := checkProgSafe_sound_raw prog (callees.map LinkedCallee.toLinkEntry) pre hsafe
    a0 a1 a2 a3 mem readable writable hpre
  exact evalScalarCallStmt_frame_preserved (callees.map LinkedCallee.toLinkEntry)
    (fun e he => by rcases List.mem_map.mp he with ⟨lc, hlc, rfl⟩; exact hframes lc hlc)
    prog.body readable writable (initSlotEnv a0 a1 a2 a3) mem hps.2

private def callLinkPostToMemPost (st : CallLinkState) : MemAbiPostState :=
  { rax := st.rax, rbx := st.rbx, rbp := st.rbp, r12 := st.r12, r13 := st.r13,
    r14 := st.r14, r15 := st.r15, rsp := st.rsp, retPc := st.retPc,
    flags := { zf := some st.flags.zf, sf := some st.flags.sf,
               of := some st.flags.of, cf := some st.flags.cf },
    mem := st.mem }

private def defaultCallHavoc : Nat → CallerSavedHavoc := fun _ =>
  { rcx := 0#64, rdx := 0#64, rsi := 0#64, rdi := 0#64,
    r8 := 0#64, r9 := 0#64, r10 := 0#64, r11 := 0#64,
    flags := { zf := false, sf := false, of := false, cf := false } }

private theorem stepCallLink_det {code : List UInt8} {linkEnv : LinkEnv}
    {havoc : Nat → CallerSavedHavoc} {s0 s1 s2 : CallLinkState}
    (h1 : StepCallLink code linkEnv havoc s0 s1)
    (h2 : StepCallLink code linkEnv havoc s0 s2) : s1 = s2 := by
  cases h1 with
  | pushRbx _ hd1 _ => cases h2 with | pushRbx _ hd2 _ => rfl | _ => simp_all
  | popRbx _ hd1 hs1 _ _ =>
    cases h2 with
    | popRbx _ hd2 hs2 _ _ => rw [hs1] at hs2; injection hs2 with hv hr; subst hv; subst hr; rfl
    | _ => simp_all
  | subRspImm32 _ hd1 _ =>
    cases h2 with
    | subRspImm32 _ hd2 _ => rw [hd1] at hd2; injection hd2 with hp; injection hp with hi _; cases hi; rfl
    | _ => simp_all
  | addRspImm32 _ hd1 _ _ =>
    cases h2 with
    | addRspImm32 _ hd2 _ _ => rw [hd1] at hd2; injection hd2 with hp; injection hp with hi _; cases hi; rfl
    | _ => simp_all
  | loadSlot _ hd1 _ =>
    cases h2 with
    | loadSlot _ hd2 _ => rw [hd1] at hd2; injection hd2 with hp; injection hp with hi _; cases hi; rfl
    | _ => simp_all
  | storeSlot _ hd1 _ =>
    cases h2 with
    | storeSlot _ hd2 _ => rw [hd1] at hd2; injection hd2 with hp; injection hp with hi _; cases hi; rfl
    | _ => simp_all
  | movabsRax _ hd1 =>
    cases h2 with
    | movabsRax _ hd2 => rw [hd1] at hd2; injection hd2 with hp; injection hp with hi _; cases hi; rfl
    | _ => simp_all
  | addRaxRcx _ hd1 => cases h2 with | addRaxRcx _ hd2 => rfl | _ => simp_all
  | subRaxRcx _ hd1 => cases h2 with | subRaxRcx _ hd2 => rfl | _ => simp_all
  | imulRaxRcx _ hd1 => cases h2 with | imulRaxRcx _ hd2 => rfl | _ => simp_all
  | andRaxRcx _ hd1 => cases h2 with | andRaxRcx _ hd2 => rfl | _ => simp_all
  | orRaxRcx _ hd1 => cases h2 with | orRaxRcx _ hd2 => rfl | _ => simp_all
  | xorRaxRcx _ hd1 => cases h2 with | xorRaxRcx _ hd2 => rfl | _ => simp_all
  | shlRaxCl _ hd1 => cases h2 with | shlRaxCl _ hd2 => rfl | _ => simp_all
  | shrRaxCl _ hd1 => cases h2 with | shrRaxCl _ hd2 => rfl | _ => simp_all
  | cmpRaxRcx _ hd1 => cases h2 with | cmpRaxRcx _ hd2 => rfl | _ => simp_all
  | seteAl _ hd1 => cases h2 with | seteAl _ hd2 => rfl | _ => simp_all
  | setneAl _ hd1 => cases h2 with | setneAl _ hd2 => rfl | _ => simp_all
  | setbAl _ hd1 => cases h2 with | setbAl _ hd2 => rfl | _ => simp_all
  | setbeAl _ hd1 => cases h2 with | setbeAl _ hd2 => rfl | _ => simp_all
  | setlAl _ hd1 => cases h2 with | setlAl _ hd2 => rfl | _ => simp_all
  | setleAl _ hd1 => cases h2 with | setleAl _ hd2 => rfl | _ => simp_all
  | movzxRaxAl _ hd1 => cases h2 with | movzxRaxAl _ hd2 => rfl | _ => simp_all
  | loadMem _ hd1 _ =>
    cases h2 with
    | loadMem _ hd2 _ => rw [hd1] at hd2; injection hd2 with hp; injection hp with hw hl; cases hw; subst hl; rfl
    | _ => simp_all
  | testRaxRax _ hd1 => cases h2 with | testRaxRax _ hd2 => rfl | _ => simp_all
  | jeRel32 _ hd1 ht1 =>
    cases h2 with
    | jeRel32 _ hd2 ht2 =>
      rw [hd1] at hd2; injection hd2 with hp; injection hp with hd _; cases hd
      split at ht1 <;> rename_i hzf <;> simp only [hzf, ↓reduceIte] at ht2
      · have hnp : _ = _ := Int.ofNat.inj (ht1.symm.trans ht2); subst hnp; rfl
      · subst ht1; subst ht2; rfl
    | _ => simp_all
  | jaeRel32 _ hd1 ht1 =>
    cases h2 with
    | jaeRel32 _ hd2 ht2 =>
      rw [hd1] at hd2; injection hd2 with hp; injection hp with hd _; cases hd
      split at ht1 <;> rename_i hcf <;> simp only [hcf, ↓reduceIte] at ht2
      · have hnp : _ = _ := Int.ofNat.inj (ht1.symm.trans ht2); subst hnp; rfl
      · subst ht1; subst ht2; rfl
    | _ => simp_all
  | jmpRel32 _ hd1 ht1 =>
    cases h2 with
    | jmpRel32 _ hd2 ht2 =>
      rw [hd1] at hd2; injection hd2 with hp; injection hp with hd _; cases hd
      have hnp : _ = _ := Int.ofNat.inj (ht1.symm.trans ht2); subst hnp; rfl
    | _ => simp_all
  | callRel32 _ hd1 ht1 hl1 _ _ _ =>
    cases h2 with
    | callRel32 _ hd2 ht2 hl2 _ _ _ =>
      rw [hd1] at hd2; injection hd2 with hp; injection hp with hd _; cases hd
      have hnp : _ = _ := Int.ofNat.inj (ht1.symm.trans ht2); subst hnp
      rw [hl1] at hl2; injection hl2 with hc; subst hc; rfl
    | _ => simp_all
  | xorEaxEax _ hd1 => cases h2 with | xorEaxEax _ hd2 => rfl | _ => simp_all
  | incRax _ hd1 => cases h2 with | incRax _ hd2 => rfl | _ => simp_all
  | ret _ hd1 _ _ _ => cases h2 with | ret _ hd2 _ _ _ => rfl | _ => simp_all

/-- Deterministic concrete linked-binary step function parameterized by an explicit
adversarial `havoc : Nat → CallerSavedHavoc` schedule: executes non-`call` instructions directly
from `linkedImage` and on `callRel32` verifies `hasBytesAt linkedImage targetOff lc.calleeBytes`
and invokes the concrete callee executor `lc.execFn lc.calleeBytes`. -/
noncomputable def stepLinkedConcreteDetWithHavoc (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) (st : CallLinkState) : Option CallLinkState :=
  open Classical in
  if st.halted then none
  else
    match decodeCallLinkAt linkedImage st.pc with
    | some (.callRel32 disp, 5) =>
      if h : ∃ (targetOff : Nat) (lc : LinkedCallee),
          (st.pc + 5 : Int) + disp.toInt = (targetOff : Int) ∧
          lc ∈ callees ∧ lc.targetOff = targetOff ∧
          hasBytesAt linkedImage targetOff lc.calleeBytes ∧
          st.rsp.toNat % 16 = 0 ∧
          st.stackDepth + 8 + lc.contract.calleeStackBytes ≤ st.stackLimit ∧
          lc.contract.precond st.rdi st.rsi st.rdx st.rcx st.mem st.readable st.writable then
        let h1 := Classical.choose_spec h
        let lc := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let cInit : MemAbiInitState :=
          { rdi := st.rdi, rsi := st.rsi, rdx := st.rdx, rcx := st.rcx,
            rax0 := st.rax, r8_0 := st.r8, r9_0 := st.r9, r10_0 := st.r10, r11_0 := st.r11,
            rbx0 := st.rbx, rbp0 := st.rbp, r12_0 := st.r12, r13_0 := st.r13,
            r14_0 := st.r14, r15_0 := st.r15, rsp0 := st.rsp - 8#64,
            zf0 := some st.flags.zf, sf0 := some st.flags.sf,
            of0 := some st.flags.of, cf0 := some st.flags.cf,
            mem0 := st.mem, readable := st.readable, retAddr := BitVec.ofNat 64 (st.pc + 5) }
        have halign_c : cInit.rsp0.toNat % 16 = 8 := by
          have halign := h2.2.2.2.2.1
          have hsub : (st.rsp - 8#64).toNat = (2 ^ 64 - 8 + st.rsp.toNat) % 2 ^ 64 := BitVec.toNat_sub st.rsp 8#64
          have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
          simpa [cInit] using (by omega : ((2 ^ 64 - 8 + st.rsp.toNat) % 2 ^ 64) % 16 = 8)
        let hc := lc.sound cInit st.writable halign_c h2.2.2.2.2.2.2
        let cPost := Classical.choose (Classical.choose_spec hc)
        let hv := havoc st.callCount
        some
          { st with
            rax := cPost.rax, mem := cPost.mem,
            rbx := cPost.rbx, rbp := cPost.rbp,
            r12 := cPost.r12, r13 := cPost.r13, r14 := cPost.r14, r15 := cPost.r15,
            rcx := hv.rcx, rdx := hv.rdx, rsi := hv.rsi, rdi := hv.rdi,
            r8 := hv.r8, r9 := hv.r9, r10 := hv.r10, r11 := hv.r11,
            flags := hv.flags,
            maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + lc.contract.calleeStackBytes),
            pc := st.pc + 5,
            callCount := st.callCount + 1 }
      else none
    | _ =>
      if h : ∃ st', StepCallLink linkedImage (fun _ => none) havoc st st' then
        some (Classical.choose h)
      else none

noncomputable def stepLinkedConcreteDet (linkedImage : List UInt8) (callees : List LinkedCallee)
    (st : CallLinkState) : Option CallLinkState :=
  stepLinkedConcreteDetWithHavoc linkedImage callees defaultCallHavoc st

noncomputable def runLinkedConcreteDetState (linkedImage : List UInt8) (callees : List LinkedCallee)
    (havoc : Nat → CallerSavedHavoc) : Nat → CallLinkState → Option CallLinkState
  | 0, st => if st.halted then some st else none
  | fuel + 1, st =>
    if st.halted then some st
    else
      match stepLinkedConcreteDetWithHavoc linkedImage callees havoc st with
      | some st' => runLinkedConcreteDetState linkedImage callees havoc fuel st'
      | none => none

noncomputable def runLinkedConcreteDet (linkedImage : List UInt8) (callees : List LinkedCallee)
    (fuel : Nat) (st : CallLinkState) : Option MemAbiPostState :=
  Option.map callLinkPostToMemPost
    (runLinkedConcreteDetState linkedImage callees defaultCallHavoc fuel st)

/-- Concrete linked-binary executor adapter compatible with `CalleeSound`. -/
noncomputable def execLinkedCalleeFn
    (callees : List LinkedCallee) (stackLimit : Nat)
    (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  runLinkedConcreteDet bytes callees fuel (initCallLinkState init writable stackLimit init.mem0)

/-- Concrete linked-binary peak-stack observer reading `CallLinkState.maxStackUsed` directly
from `runLinkedConcreteDetState` (for `CalleeResourceSound`!). -/
noncomputable def peakStackLinkedCalleeFn
    (callees : List LinkedCallee) (stackLimit : Nat)
    (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  Option.map CallLinkState.maxStackUsed
    (runLinkedConcreteDetState bytes callees defaultCallHavoc fuel (initCallLinkState init writable stackLimit init.mem0))

private theorem linkedCallee_unique_target {callees : List LinkedCallee}
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    {lc1 lc2 : LinkedCallee} (h1 : lc1 ∈ callees) (h2 : lc2 ∈ callees)
    (heq : lc1.targetOff = lc2.targetOff) : lc1 = lc2 := by
  have aux : ∀ (cs : List LinkedCallee) (seen : List Nat),
      linkTargetsDistinctAux (cs.map LinkedCallee.toLinkEntry) seen = true →
      ∀ a b, a ∈ cs → b ∈ cs → a.targetOff = b.targetOff → a = b := by
    intro cs
    induction cs with
    | nil => intro _ _ _ _ ha; cases ha
    | cons c rest ih =>
      intro seen hwf' a b ha hb hteq
      simp only [List.map_cons, linkTargetsDistinctAux, Bool.and_eq_true] at hwf'
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exfalso
        have hne := linkTargetsDistinctAux_not_mem hwf'.2 (List.mem_cons_self ..) b.toLinkEntry (List.mem_map_of_mem hb')
        exact hne hteq.symm
      · exfalso
        have hne := linkTargetsDistinctAux_not_mem hwf'.2 (List.mem_cons_self ..) a.toLinkEntry (List.mem_map_of_mem ha')
        exact hne hteq
      · exact ih (c.targetOff :: seen) hwf'.2 a b ha' hb' hteq
  exact aux callees [] hwf lc1 lc2 h1 h2 heq

private theorem step_lift_to_concreteDetWithHavoc
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hstep : StepCallLink callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc s0 s1) :
    s0.halted = false ∧ stepLinkedConcreteDetWithHavoc linkedImage callees havoc s0 = some s1 := by
  open Classical in
  rcases hlayout with ⟨hcaller_lt, ⟨tail, rfl⟩, hcallees_bytes⟩
  have hnonCall : ∀ {ins : CallLinkInstr} {n : Nat},
      s0.halted = false →
      decodeCallLinkAt (callerBytes ++ tail) s0.pc = some (ins, n) →
      (∀ d, ins ≠ .callRel32 d) →
      StepCallLink (callerBytes ++ tail) (fun _ => none) havoc s0 s1 →
      s0.halted = false ∧ stepLinkedConcreteDetWithHavoc (callerBytes ++ tail) callees havoc s0 = some s1 := by
    intro ins n hrun hdec hnot hst_def
    refine ⟨hrun, ?_⟩
    unfold stepLinkedConcreteDetWithHavoc
    rw [hrun]; simp only [Bool.false_eq_true, ↓reduceIte, hdec]
    have hex : ∃ st', StepCallLink (callerBytes ++ tail) (fun _ => none) havoc s0 st' := ⟨s1, hst_def⟩
    have hch : Classical.choose hex = s1 := stepCallLink_det (Classical.choose_spec hex) hst_def
    cases ins with
    | callRel32 d => exact absurd rfl (hnot d)
    | _ => simp only [dite_eq_left_of_eq_true (eq_true hex), hch]
  cases hstep with
  | callRel32 hrun hdec htarget hlink halign hlim hpre =>
    rename_i disp targetOff c
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    have hpc_lt : s0.pc < callerBytes.length := by
      exact Nat.lt_of_not_ge fun hge => by
        have hnil : callerBytes.drop s0.pc = [] := List.drop_eq_nil_of_le hge
        simp [decodeCallLinkAt, hnil, decodeCallLinkBytes] at hdec
    have hdisp_lt : disp.toInt < 2 ^ 31 := BitVec.toInt_lt (x := disp)
    have htarget_lt : targetOff < 2 ^ 64 := by omega
    have hlc_ex : ∃ lc ∈ callees, lc.targetOff = targetOff ∧ lc.contract = c := by
      unfold mkLinkEnv at hlink
      cases hf : (callees.map LinkedCallee.toLinkEntry).find?
          (fun e => BitVec.ofNat 64 e.targetOff == BitVec.ofNat 64 targetOff) with
      | none => rw [hf] at hlink; cases hlink
      | some e =>
        rw [hf] at hlink
        injection hlink with hc
        have hmem_e := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        rcases List.mem_map.mp hmem_e with ⟨lc, hlc_mem, hlc_eq⟩
        have hlt_e : e.targetOff < 2 ^ 31 := (linkTargetsDistinctAux_bound hwf e hmem_e).1
        have hnat : lc.targetOff = targetOff := by
          have heq : BitVec.ofNat 64 e.targetOff = BitVec.ofNat 64 targetOff := eq_of_beq hpred
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          rw [← hlc_eq] at this; exact this
        rw [← hlc_eq] at hc
        exact ⟨lc, hlc_mem, hnat, hc⟩
    rcases hlc_ex with ⟨lc, hmem_lc, hoff_eq, hc_eq⟩
    subst hc_eq
    have hbytes : hasBytesAt (callerBytes ++ tail) targetOff lc.calleeBytes := by
      rw [← hoff_eq]; exact hcallees_bytes lc hmem_lc
    refine ⟨hrun, ?_⟩
    unfold stepLinkedConcreteDetWithHavoc
    rw [hrun]; simp only [Bool.false_eq_true, ↓reduceIte, hdec']
    have hex : ∃ (targetOff' : Nat) (lc' : LinkedCallee),
        (s0.pc + 5 : Int) + disp.toInt = (targetOff' : Int) ∧
        lc' ∈ callees ∧ lc'.targetOff = targetOff' ∧
        hasBytesAt (callerBytes ++ tail) targetOff' lc'.calleeBytes ∧
        s0.rsp.toNat % 16 = 0 ∧
        s0.stackDepth + 8 + lc'.contract.calleeStackBytes ≤ s0.stackLimit ∧
        lc'.contract.precond s0.rdi s0.rsi s0.rdx s0.rcx s0.mem s0.readable s0.writable :=
      ⟨targetOff, lc, htarget, hmem_lc, hoff_eq, hbytes, halign, hlim, hpre⟩
    simp only [dite_eq_left_of_eq_true (eq_true hex)]
    have ht_eq : Classical.choose hex = targetOff :=
      Int.ofNat.inj ((Classical.choose_spec (Classical.choose_spec hex)).1.symm.trans htarget)
    have hlc_eq : Classical.choose (Classical.choose_spec hex) = lc :=
      linkedCallee_unique_target hwf (Classical.choose_spec (Classical.choose_spec hex)).2.1 hmem_lc
        ((Classical.choose_spec (Classical.choose_spec hex)).2.2.1.trans (ht_eq.trans hoff_eq.symm))
    let lc' := Classical.choose (Classical.choose_spec hex)
    let h2 := Classical.choose_spec (Classical.choose_spec hex)
    let cInit : MemAbiInitState :=
      { rdi := s0.rdi, rsi := s0.rsi, rdx := s0.rdx, rcx := s0.rcx,
        rax0 := s0.rax, r8_0 := s0.r8, r9_0 := s0.r9, r10_0 := s0.r10, r11_0 := s0.r11,
        rbx0 := s0.rbx, rbp0 := s0.rbp, r12_0 := s0.r12, r13_0 := s0.r13,
        r14_0 := s0.r14, r15_0 := s0.r15, rsp0 := s0.rsp - 8#64,
        zf0 := some s0.flags.zf, sf0 := some s0.flags.sf,
        of0 := some s0.flags.of, cf0 := some s0.flags.cf,
        mem0 := s0.mem, readable := s0.readable, retAddr := BitVec.ofNat 64 (s0.pc + 5) }
    have halign_c : cInit.rsp0.toNat % 16 = 8 := by
      have hsub : (s0.rsp - 8#64).toNat = (2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64 := BitVec.toNat_sub s0.rsp 8#64
      have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
      simpa [cInit] using (by omega : ((2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64) % 16 = 8)
    have hspec := Classical.choose_spec (Classical.choose_spec (lc'.sound cInit s0.writable halign_c h2.2.2.2.2.2.2))
    rcases hspec with ⟨_, hrax', hmem', hrbx', hrbp', hr12', hr13', hr14', hr15', _, _⟩
    have hmem_fn : (Classical.choose (Classical.choose_spec (lc'.sound cInit s0.writable halign_c h2.2.2.2.2.2.2))).mem =
        lc'.contract.specMem s0.rdi s0.rsi s0.rdx s0.rcx s0.mem := funext hmem'
    simp only [Option.some.injEq]
    rw [hrax', hmem_fn, hrbx', hrbp', hr12', hr13', hr14', hr15']
    have hlc_c : lc'.contract = lc.contract := congrArg LinkedCallee.contract hlc_eq
    simp only [cInit, hlc_c, hlc_eq]
  | pushRbx h1 h2 h3 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.pushRbx h1 (decodeCallLinkAt_append_right h2) h3)
  | popRbx h1 h2 h3 h4 h5 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.popRbx h1 (decodeCallLinkAt_append_right h2) h3 h4 h5)
  | subRspImm32 h1 h2 h3 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.subRspImm32 h1 (decodeCallLinkAt_append_right h2) h3)
  | addRspImm32 h1 h2 h3 h4 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.addRspImm32 h1 (decodeCallLinkAt_append_right h2) h3 h4)
  | loadSlot h1 h2 h3 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.loadSlot h1 (decodeCallLinkAt_append_right h2) h3)
  | storeSlot h1 h2 h3 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.storeSlot h1 (decodeCallLinkAt_append_right h2) h3)
  | movabsRax h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.movabsRax h1 (decodeCallLinkAt_append_right h2))
  | addRaxRcx h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.addRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | subRaxRcx h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.subRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | imulRaxRcx h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.imulRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | andRaxRcx h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.andRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | orRaxRcx h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.orRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | xorRaxRcx h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.xorRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | shlRaxCl h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.shlRaxCl h1 (decodeCallLinkAt_append_right h2))
  | shrRaxCl h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.shrRaxCl h1 (decodeCallLinkAt_append_right h2))
  | cmpRaxRcx h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.cmpRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | seteAl h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.seteAl h1 (decodeCallLinkAt_append_right h2))
  | setneAl h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.setneAl h1 (decodeCallLinkAt_append_right h2))
  | setbAl h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.setbAl h1 (decodeCallLinkAt_append_right h2))
  | setbeAl h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.setbeAl h1 (decodeCallLinkAt_append_right h2))
  | setlAl h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.setlAl h1 (decodeCallLinkAt_append_right h2))
  | setleAl h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.setleAl h1 (decodeCallLinkAt_append_right h2))
  | movzxRaxAl h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.movzxRaxAl h1 (decodeCallLinkAt_append_right h2))
  | loadMem h1 h2 h3 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.loadMem h1 (decodeCallLinkAt_append_right h2) h3)
  | testRaxRax h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.testRaxRax h1 (decodeCallLinkAt_append_right h2))
  | jeRel32 h1 h2 h3 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.jeRel32 h1 (decodeCallLinkAt_append_right h2) h3)
  | jaeRel32 h1 h2 h3 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.jaeRel32 h1 (decodeCallLinkAt_append_right h2) h3)
  | jmpRel32 h1 h2 h3 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.jmpRel32 h1 (decodeCallLinkAt_append_right h2) h3)
  | xorEaxEax h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.xorEaxEax h1 (decodeCallLinkAt_append_right h2))
  | incRax h1 h2 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.incRax h1 (decodeCallLinkAt_append_right h2))
  | ret h1 h2 h3 h4 h5 => exact hnonCall h1 (decodeCallLinkAt_append_right h2) (fun _ h => by cases h) (.ret h1 (decodeCallLinkAt_append_right h2) h3 h4 h5)

private theorem exec_lift_to_runConcreteDetState
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    {havoc : Nat → CallerSavedHavoc} {n : Nat} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hex : ExecCallLink callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc n s0 s1)
    (hhalt : s1.halted = true) :
    runLinkedConcreteDetState linkedImage callees havoc n s0 = some s1 := by
  induction hex with
  | zero st =>
    simp [runLinkedConcreteDetState, hhalt]
  | step hs _ ih =>
    rcases step_lift_to_concreteDetWithHavoc hlayout hwf hs with ⟨hrun, hdet⟩
    simp only [runLinkedConcreteDetState, hrun, Bool.false_eq_true, ↓reduceIte, hdet]
    exact ih hhalt

private theorem exec_lift_to_runConcreteDet
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    {n : Nat} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hex : ExecCallLink callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) defaultCallHavoc n s0 s1)
    (hhalt : s1.halted = true) :
    runLinkedConcreteDet linkedImage callees n s0 = some (callLinkPostToMemPost s1) := by
  unfold runLinkedConcreteDet
  rw [exec_lift_to_runConcreteDetState hlayout hwf hex hhalt]
  rfl

/-- **Resource-Soundness Theorem for Lifted Callers (`caller_to_callee_resource_sound`)**:
Proves `CalleeResourceSound` for any lifted caller `prog` — discharging BOTH:
- concrete peak stack usage `peakStack = post.maxStackUsed ≤ staticStackBound prog linkTable = contract.calleeStackBytes`, AND
- concrete step/fuel budget `steps ≤ callerStepBound ≤ inclusiveStepBoundRaw = contract.calleeStepBound ...`! -/
theorem caller_to_callee_resource_sound
    (fnHash : String) (arity : Nat)
    (prog : ScalarCallProg) (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (pre : EntryExtentPre)
    (harity : arityOkB arity prog pre = true)
    (hval : validateLinkedBinary prog callees callerChunks linkedImageChunks = true)
    (hsafe : checkProgSafe prog (callees.map LinkedCallee.toLinkEntry) pre = true) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let contract := callerToCalleeContract fnHash arity prog linkTable pre harity
    let stackLim := staticStackBound prog linkTable
    CalleeResourceSound (execLinkedCalleeFn callees stackLim) (peakStackLinkedCalleeFn callees stackLim)
      linkedImageChunks.flatten contract := by
  intro linkTable contract stackLim init writable halign hpre
  rcases validateLinkedBinary_implies_layout hval with ⟨hsc, hwf, hlayout⟩
  have hcaller := validateScalarCallProg_sound prog linkTable callerChunks hsc
  have hps := checkProgSafe_sound prog linkTable pre hsafe init writable hpre
  rcases hcaller init writable stackLim init.mem0 defaultCallHavoc halign (Nat.le_refl _) hps with
    ⟨steps, post, hex, hsteps_le, hhalt, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  have hstate := exec_lift_to_runConcreteDetState hlayout hwf hex hhalt
  have hrun : execLinkedCalleeFn callees stackLim linkedImageChunks.flatten writable steps init =
      some (callLinkPostToMemPost post) := by
    unfold execLinkedCalleeFn runLinkedConcreteDet
    rw [hstate]; rfl
  have hpeak : peakStackLinkedCalleeFn callees stackLim linkedImageChunks.flatten writable steps init =
      some post.maxStackUsed := by
    unfold peakStackLinkedCalleeFn
    rw [hstate]; rfl
  have hsteps_inc : steps ≤ contract.calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 := by
    have hle := callerStepBound_le_inclusiveStepBound prog callees init
    exact Nat.le_trans hsteps_le hle
  exact ⟨steps, post.maxStackUsed, callLinkPostToMemPost post, hsteps_inc, hmax, hrun, hpeak,
    hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩

/-- **True Multi-Level Compositional Closure (`caller_to_callee_contract`)**:
Turns ANY certified linked caller (`validateLinkedBinary ... = true` + `checkProgSafe ... = true`)
into a first-class **`LinkedCallee`** (with `calleeStackBytes := staticStackBound prog linkTable`,
real inclusive `calleeStepBound`, execution-derived `peakStackFn := peakStackLinkedCalleeFn`,
and `calleeBytes := linkedImageChunks.flatten`), ready to be invoked by arbitrary higher-level
callers (`A → B → C → ...`) WITHOUT re-checking or unfolding `prog` or its callees! -/
noncomputable def caller_to_callee_contract
    (fnHash : String) (arity : Nat) (targetOff : Nat)
    (prog : ScalarCallProg) (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (pre : EntryExtentPre)
    (harity : arityOkB arity prog pre = true)
    (hval : validateLinkedBinary prog callees callerChunks linkedImageChunks = true)
    (hsafe : checkProgSafe prog (callees.map LinkedCallee.toLinkEntry) pre = true)
    (_hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract) : LinkedCallee :=
  let linkTable := callees.map LinkedCallee.toLinkEntry
  let contract := callerToCalleeContract fnHash arity prog linkTable pre harity
  let stackLim := staticStackBound prog linkTable
  { targetOff := targetOff,
    contract := contract,
    calleeBytes := linkedImageChunks.flatten,
    execFn := execLinkedCalleeFn callees stackLim,
    peakStackFn := peakStackLinkedCalleeFn callees stackLim,
    sound := by
      intro init writable halign hpre
      rcases caller_to_callee_resource_sound fnHash arity prog callees callerChunks
        linkedImageChunks pre harity hval hsafe init writable halign hpre with
        ⟨fuel, _, post, _, _, hex, _, rest⟩
      exact ⟨fuel, post, hex, rest⟩ }

/-- Direct non-vacuous `CalleeResourceSound` witness for any lifted `caller_to_callee_contract` callee
(bound directly to `lc.peakStackFn`, zero `∃ peakFn` existential!). -/
theorem caller_to_callee_contract_resource_sound
    (fnHash : String) (arity : Nat) (targetOff : Nat)
    (prog : ScalarCallProg) (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (pre : EntryExtentPre)
    (harity : arityOkB arity prog pre = true)
    (hval : validateLinkedBinary prog callees callerChunks linkedImageChunks = true)
    (hsafe : checkProgSafe prog (callees.map LinkedCallee.toLinkEntry) pre = true)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract) :
    let lc := caller_to_callee_contract fnHash arity targetOff prog callees
      callerChunks linkedImageChunks pre harity hval hsafe hframes
    CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract :=
  caller_to_callee_resource_sound fnHash arity prog callees callerChunks linkedImageChunks pre
    harity hval hsafe

/-- Deterministic concrete linked-binary step function that charges **inclusive nested fuel**
(`1` for caller instructions, `1 + calleeFuel` for each `callRel32` where `calleeFuel` is the
callee's actual `CalleeResourceSound` execution fuel — recursively including grandchild and leaf
x86_64 instructions!). Closes `P1-4` Depth-3 inclusive step undercount. -/
noncomputable def stepLinkedConcreteDetInclusiveWithHavoc
    (linkedImage : List UInt8) (callees : List LinkedCallee)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (havoc : Nat → CallerSavedHavoc) (st : CallLinkState) : Option (Nat × CallLinkState) :=
  open Classical in
  if st.halted then none
  else
    match decodeCallLinkAt linkedImage st.pc with
    | some (.callRel32 disp, 5) =>
      if h : ∃ (targetOff : Nat) (lc : LinkedCallee),
          (st.pc + 5 : Int) + disp.toInt = (targetOff : Int) ∧
          lc ∈ callees ∧ lc.targetOff = targetOff ∧
          hasBytesAt linkedImage targetOff lc.calleeBytes ∧
          st.rsp.toNat % 16 = 0 ∧
          st.stackDepth + 8 + lc.contract.calleeStackBytes ≤ st.stackLimit ∧
          lc.contract.precond st.rdi st.rsi st.rdx st.rcx st.mem st.readable st.writable then
        let h1 := Classical.choose_spec h
        let lc := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let cInit : MemAbiInitState :=
          { rdi := st.rdi, rsi := st.rsi, rdx := st.rdx, rcx := st.rcx,
            rax0 := st.rax, r8_0 := st.r8, r9_0 := st.r9, r10_0 := st.r10, r11_0 := st.r11,
            rbx0 := st.rbx, rbp0 := st.rbp, r12_0 := st.r12, r13_0 := st.r13,
            r14_0 := st.r14, r15_0 := st.r15, rsp0 := st.rsp - 8#64,
            zf0 := some st.flags.zf, sf0 := some st.flags.sf,
            of0 := some st.flags.of, cf0 := some st.flags.cf,
            mem0 := st.mem, readable := st.readable, retAddr := BitVec.ofNat 64 (st.pc + 5) }
        have halign_c : cInit.rsp0.toNat % 16 = 8 := by
          have halign := h2.2.2.2.2.1
          have hsub : (st.rsp - 8#64).toNat = (2 ^ 64 - 8 + st.rsp.toNat) % 2 ^ 64 := BitVec.toNat_sub st.rsp 8#64
          have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
          simpa [cInit] using (by omega : ((2 ^ 64 - 8 + st.rsp.toNat) % 2 ^ 64) % 16 = 8)
        let hr := hres lc h2.2.1 cInit st.writable halign_c h2.2.2.2.2.2.2
        let calleeFuel := Classical.choose hr
        let hr1 := Classical.choose_spec hr
        let cPost := Classical.choose (Classical.choose_spec hr1)
        let hv := havoc st.callCount
        some (1 + calleeFuel,
          { st with
            rax := cPost.rax, mem := cPost.mem,
            rbx := cPost.rbx, rbp := cPost.rbp,
            r12 := cPost.r12, r13 := cPost.r13, r14 := cPost.r14, r15 := cPost.r15,
            rcx := hv.rcx, rdx := hv.rdx, rsi := hv.rsi, rdi := hv.rdi,
            r8 := hv.r8, r9 := hv.r9, r10 := hv.r10, r11 := hv.r11,
            flags := hv.flags,
            maxStackUsed := Nat.max st.maxStackUsed (st.stackDepth + 8 + lc.contract.calleeStackBytes),
            pc := st.pc + 5,
            callCount := st.callCount + 1 })
      else none
    | _ =>
      if h : ∃ st', StepCallLink linkedImage (fun _ => none) havoc st st' then
        some (1, Classical.choose h)
      else none

/-- Fuel-decrementing concrete linked-binary runner that deducts `1 + calleeFuel` on every
nested call — strictly failing (`none`) if `fuel` does not cover ALL nested callee/grandchild steps! -/
noncomputable def runLinkedConcreteDetInclusiveState
    (linkedImage : List UInt8) (callees : List LinkedCallee)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (havoc : Nat → CallerSavedHavoc) : Nat → CallLinkState → Option CallLinkState
  | fuel, st =>
    if st.halted then some st
    else
      match stepLinkedConcreteDetInclusiveWithHavoc linkedImage callees hres havoc st with
      | some (cost, st') =>
        if _hcost : 0 < cost ∧ cost ≤ fuel then
          runLinkedConcreteDetInclusiveState linkedImage callees hres havoc (fuel - cost) st'
        else none
      | none => none
termination_by fuel => fuel
decreasing_by omega

noncomputable def execLinkedCalleeInclusiveFn
    (callees : List LinkedCallee)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (stackLimit : Nat)
    (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  Option.map callLinkPostToMemPost
    (runLinkedConcreteDetInclusiveState bytes callees hres defaultCallHavoc fuel
      (initCallLinkState init writable stackLimit init.mem0))

noncomputable def peakStackLinkedCalleeInclusiveFn
    (callees : List LinkedCallee)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    (stackLimit : Nat)
    (bytes : List UInt8) (writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  Option.map CallLinkState.maxStackUsed
    (runLinkedConcreteDetInclusiveState bytes callees hres defaultCallHavoc fuel
      (initCallLinkState init writable stackLimit init.mem0))

private theorem step_lift_to_concreteDetInclusiveWithHavoc
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    {havoc : Nat → CallerSavedHavoc} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hstep : StepCallLink callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc s0 s1) :
    ∃ cost,
      0 < cost ∧
      cost ≤ stepCallCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) s0 ∧
      s0.halted = false ∧
      stepLinkedConcreteDetInclusiveWithHavoc linkedImage callees hres havoc s0 = some (cost, s1) := by
  open Classical in
  rcases hlayout with ⟨hcaller_lt, ⟨tail, rfl⟩, hcallees_bytes⟩
  have hnonCall : ∀ {ins : CallLinkInstr} {n : Nat},
      s0.halted = false →
      decodeCallLinkAt callerBytes s0.pc = some (ins, n) →
      (∀ d, ins ≠ .callRel32 d) →
      StepCallLink (callerBytes ++ tail) (fun _ => none) havoc s0 s1 →
      ∃ cost, 0 < cost ∧
        cost ≤ stepCallCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) s0 ∧
        s0.halted = false ∧
        stepLinkedConcreteDetInclusiveWithHavoc (callerBytes ++ tail) callees hres havoc s0 = some (cost, s1) := by
    intro ins n hrun hdec0 hnot hst_def
    have hdec := decodeCallLinkAt_append_right (tail := tail) hdec0
    have hcost1 : stepCallCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) s0 = 1 := by
      unfold stepCallCost; rw [hdec0]
      cases ins with
      | callRel32 d => exact absurd rfl (hnot d)
      | _ => rfl
    refine ⟨1, by omega, by rw [hcost1]; exact Nat.le_refl 1, hrun, ?_⟩
    unfold stepLinkedConcreteDetInclusiveWithHavoc
    rw [hrun]; simp only [Bool.false_eq_true, ↓reduceIte, hdec]
    have hex : ∃ st', StepCallLink (callerBytes ++ tail) (fun _ => none) havoc s0 st' := ⟨s1, hst_def⟩
    have hch : Classical.choose hex = s1 := stepCallLink_det (Classical.choose_spec hex) hst_def
    cases ins with
    | callRel32 d => exact absurd rfl (hnot d)
    | _ => simp only [dite_eq_left_of_eq_true (eq_true hex), hch]
  cases hstep with
  | callRel32 hrun hdec htarget hlink halign hlim hpre =>
    rename_i disp targetOff c
    have hdec' := decodeCallLinkAt_append_right (tail := tail) hdec
    have hpc_lt : s0.pc < callerBytes.length := by
      exact Nat.lt_of_not_ge fun hge => by
        have hnil : callerBytes.drop s0.pc = [] := List.drop_eq_nil_of_le hge
        simp [decodeCallLinkAt, hnil, decodeCallLinkBytes] at hdec
    have hdisp_lt : disp.toInt < 2 ^ 31 := BitVec.toInt_lt (x := disp)
    have htarget_lt : targetOff < 2 ^ 64 := by omega
    have hlc_ex : ∃ lc ∈ callees, lc.targetOff = targetOff ∧ lc.contract = c := by
      unfold mkLinkEnv at hlink
      cases hf : (callees.map LinkedCallee.toLinkEntry).find?
          (fun e => BitVec.ofNat 64 e.targetOff == BitVec.ofNat 64 targetOff) with
      | none => rw [hf] at hlink; cases hlink
      | some e =>
        rw [hf] at hlink
        injection hlink with hc
        have hmem_e := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        rcases List.mem_map.mp hmem_e with ⟨lc, hlc_mem, hlc_eq⟩
        have hlt_e : e.targetOff < 2 ^ 31 := (linkTargetsDistinctAux_bound hwf e hmem_e).1
        have hnat : lc.targetOff = targetOff := by
          have heq : BitVec.ofNat 64 e.targetOff = BitVec.ofNat 64 targetOff := eq_of_beq hpred
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          rw [← hlc_eq] at this; exact this
        rw [← hlc_eq] at hc
        exact ⟨lc, hlc_mem, hnat, hc⟩
    rcases hlc_ex with ⟨lc, hmem_lc, hoff_eq, hc_eq⟩
    subst hc_eq
    have hbytes : hasBytesAt (callerBytes ++ tail) targetOff lc.calleeBytes := by
      rw [← hoff_eq]; exact hcallees_bytes lc hmem_lc
    have hex : ∃ (targetOff' : Nat) (lc' : LinkedCallee),
        (s0.pc + 5 : Int) + disp.toInt = (targetOff' : Int) ∧
        lc' ∈ callees ∧ lc'.targetOff = targetOff' ∧
        hasBytesAt (callerBytes ++ tail) targetOff' lc'.calleeBytes ∧
        s0.rsp.toNat % 16 = 0 ∧
        s0.stackDepth + 8 + lc'.contract.calleeStackBytes ≤ s0.stackLimit ∧
        lc'.contract.precond s0.rdi s0.rsi s0.rdx s0.rcx s0.mem s0.readable s0.writable :=
      ⟨targetOff, lc, htarget, hmem_lc, hoff_eq, hbytes, halign, hlim, hpre⟩
    have ht_eq : Classical.choose hex = targetOff :=
      Int.ofNat.inj ((Classical.choose_spec (Classical.choose_spec hex)).1.symm.trans htarget)
    have hlc_eq : Classical.choose (Classical.choose_spec hex) = lc :=
      linkedCallee_unique_target hwf (Classical.choose_spec (Classical.choose_spec hex)).2.1 hmem_lc
        ((Classical.choose_spec (Classical.choose_spec hex)).2.2.1.trans (ht_eq.trans hoff_eq.symm))
    let lc' := Classical.choose (Classical.choose_spec hex)
    let h2 := Classical.choose_spec (Classical.choose_spec hex)
    let cInit : MemAbiInitState :=
      { rdi := s0.rdi, rsi := s0.rsi, rdx := s0.rdx, rcx := s0.rcx,
        rax0 := s0.rax, r8_0 := s0.r8, r9_0 := s0.r9, r10_0 := s0.r10, r11_0 := s0.r11,
        rbx0 := s0.rbx, rbp0 := s0.rbp, r12_0 := s0.r12, r13_0 := s0.r13,
        r14_0 := s0.r14, r15_0 := s0.r15, rsp0 := s0.rsp - 8#64,
        zf0 := some s0.flags.zf, sf0 := some s0.flags.sf,
        of0 := some s0.flags.of, cf0 := some s0.flags.cf,
        mem0 := s0.mem, readable := s0.readable, retAddr := BitVec.ofNat 64 (s0.pc + 5) }
    have halign_c : cInit.rsp0.toNat % 16 = 8 := by
      have hsub : (s0.rsp - 8#64).toNat = (2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64 := BitVec.toNat_sub s0.rsp 8#64
      have hpow : (2 ^ 64 : Nat) = 16 * 1152921504606846976 := rfl
      simpa [cInit] using (by omega : ((2 ^ 64 - 8 + s0.rsp.toNat) % 2 ^ 64) % 16 = 8)
    let hr := hres lc' h2.2.1 cInit s0.writable halign_c h2.2.2.2.2.2.2
    let calleeFuel := Classical.choose hr
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hr))
    rcases hspec with ⟨hfuel_le, _, _, _, hrax', hmem', hrbx', hrbp', hr12', hr13', hr14', hr15', _, _⟩
    have hmem_fn : (Classical.choose (Classical.choose_spec (Classical.choose_spec hr))).mem =
        lc'.contract.specMem s0.rdi s0.rsi s0.rdx s0.rcx s0.mem := funext hmem'
    have hlc_c : lc'.contract = lc.contract := congrArg LinkedCallee.contract hlc_eq
    have hcost_eq : stepCallCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) s0 =
        1 + lc.contract.calleeStepBound s0.rdi s0.rsi s0.rdx s0.rcx s0.mem := by
      unfold stepCallCost; rw [hdec]
      have hnonneg : ¬ ((s0.pc + 5 : Int) + disp.toInt < 0) := by omega
      have htoNat : ((s0.pc + 5 : Int) + disp.toInt).toNat = targetOff := by rw [htarget]; rfl
      simp only [hnonneg, ↓reduceIte, htoNat, hlink]
    refine ⟨1 + calleeFuel, by omega, ?_, hrun, ?_⟩
    · rw [hcost_eq, ← hlc_c]
      exact Nat.add_le_add_left hfuel_le 1
    · unfold stepLinkedConcreteDetInclusiveWithHavoc
      rw [hrun]; simp only [Bool.false_eq_true, ↓reduceIte, hdec', dite_eq_left_of_eq_true (eq_true hex)]
      simp only [Option.some.injEq, Prod.mk.injEq]
      refine ⟨rfl, ?_⟩
      rw [hrax', hmem_fn, hrbx', hrbp', hr12', hr13', hr14', hr15']
      simp only [cInit, hlc_c, hlc_eq]
  | pushRbx h1 h2 h3 => exact hnonCall h1 h2 (fun _ h => by cases h) (.pushRbx h1 (decodeCallLinkAt_append_right h2) h3)
  | popRbx h1 h2 h3 h4 h5 => exact hnonCall h1 h2 (fun _ h => by cases h) (.popRbx h1 (decodeCallLinkAt_append_right h2) h3 h4 h5)
  | subRspImm32 h1 h2 h3 => exact hnonCall h1 h2 (fun _ h => by cases h) (.subRspImm32 h1 (decodeCallLinkAt_append_right h2) h3)
  | addRspImm32 h1 h2 h3 h4 => exact hnonCall h1 h2 (fun _ h => by cases h) (.addRspImm32 h1 (decodeCallLinkAt_append_right h2) h3 h4)
  | loadSlot h1 h2 h3 => exact hnonCall h1 h2 (fun _ h => by cases h) (.loadSlot h1 (decodeCallLinkAt_append_right h2) h3)
  | storeSlot h1 h2 h3 => exact hnonCall h1 h2 (fun _ h => by cases h) (.storeSlot h1 (decodeCallLinkAt_append_right h2) h3)
  | movabsRax h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.movabsRax h1 (decodeCallLinkAt_append_right h2))
  | addRaxRcx h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.addRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | subRaxRcx h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.subRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | imulRaxRcx h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.imulRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | andRaxRcx h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.andRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | orRaxRcx h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.orRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | xorRaxRcx h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.xorRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | shlRaxCl h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.shlRaxCl h1 (decodeCallLinkAt_append_right h2))
  | shrRaxCl h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.shrRaxCl h1 (decodeCallLinkAt_append_right h2))
  | cmpRaxRcx h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.cmpRaxRcx h1 (decodeCallLinkAt_append_right h2))
  | seteAl h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.seteAl h1 (decodeCallLinkAt_append_right h2))
  | setneAl h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.setneAl h1 (decodeCallLinkAt_append_right h2))
  | setbAl h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.setbAl h1 (decodeCallLinkAt_append_right h2))
  | setbeAl h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.setbeAl h1 (decodeCallLinkAt_append_right h2))
  | setlAl h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.setlAl h1 (decodeCallLinkAt_append_right h2))
  | setleAl h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.setleAl h1 (decodeCallLinkAt_append_right h2))
  | movzxRaxAl h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.movzxRaxAl h1 (decodeCallLinkAt_append_right h2))
  | loadMem h1 h2 h3 => exact hnonCall h1 h2 (fun _ h => by cases h) (.loadMem h1 (decodeCallLinkAt_append_right h2) h3)
  | testRaxRax h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.testRaxRax h1 (decodeCallLinkAt_append_right h2))
  | jeRel32 h1 h2 h3 => exact hnonCall h1 h2 (fun _ h => by cases h) (.jeRel32 h1 (decodeCallLinkAt_append_right h2) h3)
  | jaeRel32 h1 h2 h3 => exact hnonCall h1 h2 (fun _ h => by cases h) (.jaeRel32 h1 (decodeCallLinkAt_append_right h2) h3)
  | jmpRel32 h1 h2 h3 => exact hnonCall h1 h2 (fun _ h => by cases h) (.jmpRel32 h1 (decodeCallLinkAt_append_right h2) h3)
  | xorEaxEax h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.xorEaxEax h1 (decodeCallLinkAt_append_right h2))
  | incRax h1 h2 => exact hnonCall h1 h2 (fun _ h => by cases h) (.incRax h1 (decodeCallLinkAt_append_right h2))
  | ret h1 h2 h3 h4 h5 => exact hnonCall h1 h2 (fun _ h => by cases h) (.ret h1 (decodeCallLinkAt_append_right h2) h3 h4 h5)

private theorem exec_lift_to_runConcreteDetInclusiveState
    {callerBytes linkedImage : List UInt8} {callees : List LinkedCallee}
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract)
    {havoc : Nat → CallerSavedHavoc} {n total : Nat} {s0 s1 : CallLinkState}
    (hlayout : LinkedImageLayout callerBytes linkedImage callees)
    (hwf : linkTableWellFormed (callees.map LinkedCallee.toLinkEntry) = true)
    (hex : ExecCallLinkCost callerBytes (mkLinkEnv (callees.map LinkedCallee.toLinkEntry)) havoc n total s0 s1)
    (hhalt : s1.halted = true) :
    ∃ actualTotal,
      actualTotal ≤ total ∧
      runLinkedConcreteDetInclusiveState linkedImage callees hres havoc actualTotal s0 = some s1 := by
  induction hex with
  | zero st =>
    refine ⟨0, Nat.le_refl 0, ?_⟩
    rw [runLinkedConcreteDetInclusiveState]; simp [hhalt]
  | step hs _ ih =>
    rcases step_lift_to_concreteDetInclusiveWithHavoc hres hlayout hwf hs with
      ⟨cost, hcost_pos, hcost_le, hrun, hdet⟩
    rcases ih hhalt with ⟨remTotal, hrem_le, hrunRem⟩
    refine ⟨cost + remTotal, Nat.add_le_add hcost_le hrem_le, ?_⟩
    rw [runLinkedConcreteDetInclusiveState]
    simp only [hrun, Bool.false_eq_true, ↓reduceIte, hdet]
    have hcond : 0 < cost ∧ cost ≤ cost + remTotal := ⟨hcost_pos, Nat.le_add_right cost remTotal⟩
    simp only [dite_eq_left_of_eq_true (eq_true hcond), Nat.add_sub_cancel_left]
    exact hrunRem

/-- **Truly-Inclusive Multi-Level Resource Soundness (`caller_to_callee_inclusive_resource_sound_core`)**:
Proves `CalleeResourceSound` for `execLinkedCalleeInclusiveFn` + `peakStackLinkedCalleeInclusiveFn`
where `fuel = actualTotal` strictly accounts for caller instructions PLUS ALL nested callee,
grandchild, and leaf x86_64 instructions (never caller-only `steps`!). -/
theorem caller_to_callee_inclusive_resource_sound_core
    (fnHash : String) (arity : Nat)
    (prog : ScalarCallProg) (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (pre : EntryExtentPre)
    (harity : arityOkB arity prog pre = true)
    (hval : validateLinkedBinary prog callees callerChunks linkedImageChunks = true)
    (hsafe : checkProgSafe prog (callees.map LinkedCallee.toLinkEntry) pre = true)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract) :
    let linkTable := callees.map LinkedCallee.toLinkEntry
    let contract := callerToCalleeContract fnHash arity prog linkTable pre harity
    let stackLim := staticStackBound prog linkTable
    CalleeResourceSound (execLinkedCalleeInclusiveFn callees hres stackLim)
      (peakStackLinkedCalleeInclusiveFn callees hres stackLim)
      linkedImageChunks.flatten contract := by
  intro linkTable contract stackLim init writable halign hpre
  rcases validateLinkedBinary_implies_layout hval with ⟨hsc, hwf, hlayout⟩
  have hcaller := validateScalarCallProg_inclusive_sound prog linkTable callerChunks hsc
  have hps := checkProgSafe_sound prog linkTable pre hsafe init writable hpre
  rcases hcaller init writable stackLim init.mem0 defaultCallHavoc halign (Nat.le_refl _) hps with
    ⟨_, absTotal, post, hex, _, htot_le, hhalt, hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret, hmax⟩
  rcases exec_lift_to_runConcreteDetInclusiveState hres hlayout hwf hex hhalt with
    ⟨actualTotal, hact_le, hstate⟩
  have hrun : execLinkedCalleeInclusiveFn callees hres stackLim linkedImageChunks.flatten writable actualTotal init =
      some (callLinkPostToMemPost post) := by
    unfold execLinkedCalleeInclusiveFn
    rw [hstate]; rfl
  have hpeak : peakStackLinkedCalleeInclusiveFn callees hres stackLim linkedImageChunks.flatten writable actualTotal init =
      some post.maxStackUsed := by
    unfold peakStackLinkedCalleeInclusiveFn
    rw [hstate]; rfl
  exact ⟨actualTotal, post.maxStackUsed, callLinkPostToMemPost post,
    Nat.le_trans hact_le htot_le, hmax, hrun, hpeak,
    hrax, hmem, hrbx, hrbp, hr12, hr13, hr14, hr15, hrsp, hret⟩

/-- **Truly-Inclusive Multi-Level Compositional Closure (`caller_to_callee_inclusive_contract`)**:
Lifts a certified linked caller whose callees are resource-sound into a first-class `LinkedCallee`
whose `execFn` (`execLinkedCalleeInclusiveFn`) and `peakStackFn` (`peakStackLinkedCalleeInclusiveFn`)
strictly account for ALL nested callee/grandchild/leaf execution fuel! -/
noncomputable def caller_to_callee_inclusive_contract
    (fnHash : String) (arity : Nat) (targetOff : Nat)
    (prog : ScalarCallProg) (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (pre : EntryExtentPre)
    (harity : arityOkB arity prog pre = true)
    (hval : validateLinkedBinary prog callees callerChunks linkedImageChunks = true)
    (hsafe : checkProgSafe prog (callees.map LinkedCallee.toLinkEntry) pre = true)
    (_hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract) : LinkedCallee :=
  let linkTable := callees.map LinkedCallee.toLinkEntry
  let contract := callerToCalleeContract fnHash arity prog linkTable pre harity
  let stackLim := staticStackBound prog linkTable
  { targetOff := targetOff,
    contract := contract,
    calleeBytes := linkedImageChunks.flatten,
    execFn := execLinkedCalleeInclusiveFn callees hres stackLim,
    peakStackFn := peakStackLinkedCalleeInclusiveFn callees hres stackLim,
    sound := by
      intro init writable halign hpre
      rcases caller_to_callee_inclusive_resource_sound_core fnHash arity prog callees callerChunks
        linkedImageChunks pre harity hval hsafe hres init writable halign hpre with
        ⟨fuel, _, post, _, _, hex, _, rest⟩
      exact ⟨fuel, post, hex, rest⟩ }

/-- Direct non-vacuous `CalleeResourceSound` witness for any lifted `caller_to_callee_inclusive_contract` callee! -/
theorem caller_to_callee_inclusive_contract_resource_sound
    (fnHash : String) (arity : Nat) (targetOff : Nat)
    (prog : ScalarCallProg) (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (pre : EntryExtentPre)
    (harity : arityOkB arity prog pre = true)
    (hval : validateLinkedBinary prog callees callerChunks linkedImageChunks = true)
    (hsafe : checkProgSafe prog (callees.map LinkedCallee.toLinkEntry) pre = true)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract) :
    let lc := caller_to_callee_inclusive_contract fnHash arity targetOff prog callees
      callerChunks linkedImageChunks pre harity hval hsafe hframes hres
    CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract :=
  caller_to_callee_inclusive_resource_sound_core fnHash arity prog callees callerChunks linkedImageChunks pre
    harity hval hsafe hres

/-- **Depth-Composing Inclusive Resource Soundness (`caller_to_callee_inclusive_resource_sound`)**:
Given a certified caller whose callees are frame-preserving and resource-sound (`hres`),
combines BOTH:
1. Non-vacuous `CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract` for the lifted
   `caller_to_callee_inclusive_contract` callee (whose `execFn` strictly deducts ALL nested callee/grandchild
   fuel and whose `peakStackFn` reads `maxStackUsed` directly from execution!), AND
2. Full `ExecLinkedBinaryResource` inclusive-step soundness (unit: modeled x86_64 instructions /
   abstract steps, never OoO CPU cycles) directly bounded by the lifted contract's
   `calleeStepBound` and `calleeStackBytes`, universally over all `stackMem0 : Mem` and `havoc`! -/
theorem caller_to_callee_inclusive_resource_sound
    (fnHash : String) (arity : Nat) (targetOff : Nat)
    (prog : ScalarCallProg) (callees : List LinkedCallee)
    (callerChunks linkedImageChunks : List (List UInt8))
    (pre : EntryExtentPre)
    (harity : arityOkB arity prog pre = true)
    (hval : validateLinkedBinary prog callees callerChunks linkedImageChunks = true)
    (hsafe : checkProgSafe prog (callees.map LinkedCallee.toLinkEntry) pre = true)
    (hframes : ∀ lc ∈ callees, CalleeFramePreserving lc.contract)
    (hres : ∀ lc ∈ callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract) :
    let lc := caller_to_callee_inclusive_contract fnHash arity targetOff prog callees
      callerChunks linkedImageChunks pre harity hval hsafe hframes hres
    CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract ∧
    (∀ (init : MemAbiInitState) (writable : List MemRange) (stackMem0 : Mem),
      init.rsp0.toNat % 16 = 8 →
      StackMemDisjoint init.rsp0 lc.contract.calleeStackBytes init.readable writable →
      lc.contract.precond init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable →
      ∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps totalSteps : Nat) (post : CallLinkState),
        ExecLinkedBinaryResource lc.calleeBytes callees havoc steps totalSteps
          (initCallLinkState init writable lc.contract.calleeStackBytes stackMem0) post ∧
        steps ≤ callerStepBound prog (callees.map LinkedCallee.toLinkEntry) init ∧
        totalSteps ≤ lc.contract.calleeStepBound init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
        post.halted = true ∧
        post.rax = lc.contract.specRet init.rdi init.rsi init.rdx init.rcx init.mem0 ∧
        (∀ addr : BitVec 64, post.mem addr = lc.contract.specMem init.rdi init.rsi init.rdx init.rcx init.mem0 addr) ∧
        memFramePreserved init.mem0 post.mem writable ∧
        post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
        post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
        post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
        post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
        post.maxStackUsed ≤ lc.contract.calleeStackBytes) := by
  refine ⟨caller_to_callee_inclusive_contract_resource_sound fnHash arity targetOff prog callees
    callerChunks linkedImageChunks pre harity hval hsafe hframes hres, ?_⟩
  intro init writable stackMem0 halign hdisj hpre havoc
  have hps := checkProgSafe_sound prog (callees.map LinkedCallee.toLinkEntry) pre hsafe init writable hpre
  exact validateLinkedBinary_inclusive_sound prog callees callerChunks linkedImageChunks
    hval hframes hres init writable (staticStackBound prog (callees.map LinkedCallee.toLinkEntry))
    stackMem0 halign (Nat.le_refl _) hdisj hps havoc

/-! ============================================================================
    SECTION 5E: Constructive Non-Vacuity Satisfiability Checker (`checkEntryExtentPreSat`)
    ============================================================================ -/

theorem foldl_max_ge {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) (init : Nat) :
    init ≤ l.foldl (fun acc x => if p x then Nat.max acc (f x) else acc) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl init
  | cons a tl ih =>
    simp only [List.foldl]
    have hstep : init ≤ (if p a then Nat.max init (f a) else init) := by
      split
      · exact Nat.le_max_left init (f a)
      · exact Nat.le_refl init
    exact Nat.le_trans hstep (ih _)

theorem foldl_max_mem {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) (init : Nat)
    {x : α} (hx : x ∈ l) (hp : p x = true) :
    f x ≤ l.foldl (fun acc y => if p y then Nat.max acc (f y) else acc) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.foldl]
    rcases List.mem_cons.mp hx with rfl | htl
    · rw [hp]; simp only [↓reduceIte]
      exact Nat.le_trans (Nat.le_max_right init (f x)) (foldl_max_ge tl p f _)
    · exact ih _ htl

theorem foldl_min_le {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) (init : Nat) :
    l.foldl (fun acc x => if p x then Nat.min acc (f x) else acc) init ≤ init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl init
  | cons a tl ih =>
    simp only [List.foldl]
    have hstep : (if p a then Nat.min init (f a) else init) ≤ init := by
      split
      · exact Nat.min_le_left init (f a)
      · exact Nat.le_refl init
    exact Nat.le_trans (ih _) hstep

theorem foldl_min_mem {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) (init : Nat)
    {x : α} (hx : x ∈ l) (hp : p x = true) :
    l.foldl (fun acc y => if p y then Nat.min acc (f y) else acc) init ≤ f x := by
  induction l generalizing init with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.foldl]
    rcases List.mem_cons.mp hx with rfl | htl
    · rw [hp]; simp only [↓reduceIte]
      exact Nat.le_trans (foldl_min_le tl p f _) (Nat.min_le_right init (f x))
    · exact ih _ htl

theorem inRangeSpanB_self (base len : BitVec 64) :
    inRangeSpanB base len.toNat (base, len) = true := by
  unfold inRangeSpanB
  have hof : BitVec.ofNat 64 len.toNat = len :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt len.isLt])
  simp only [hof, Bool.and_eq_true, BitVec.ule, decide_eq_true_eq]
  refine ⟨Nat.le_refl _, ?_⟩
  have hsub1 : base - base = 0#64 := BitVec.sub_self base
  rw [hsub1]
  exact Nat.zero_le _

theorem spanInRanges_of_mem {base len : BitVec 64} {ranges : List MemRange}
    (hnoWrap : noWrapB (base, len) = true) (hmem : (base, len) ∈ ranges) :
    spanInRanges base len ranges := by
  refine ⟨hnoWrap, Or.inr ?_⟩
  exact (inAnyRangeSpanB_iff_exists base len.toNat ranges).mpr ⟨(base, len), hmem, inRangeSpanB_self base len⟩

theorem noWrapB_of_lt_2_62 {r : MemRange} (h1 : r.1.toNat < 2 ^ 62) (h2 : r.2.toNat < 2 ^ 62) :
    noWrapB r = true :=
  (noWrapB_iff_add_lt r).mpr (Or.inr (by omega))

/-- Canonical aligned high stack pointer (`rsp0 = 0xF000000000000008#64`, `rsp0 % 16 = 8`),
strictly above `[0, 2^63)` for any `stackLimit ≤ 2^60`! -/
def nonVacHighRsp0 : BitVec 64 := 0xF000000000000008#64

theorem nonVacHighRsp0_aligned : nonVacHighRsp0.toNat % 16 = 8 := by decide

private theorem highRsp0_sub_toNat {stackLimit : Nat} (hlim : stackLimit ≤ 2 ^ 60) :
    (nonVacHighRsp0 - BitVec.ofNat 64 stackLimit).toNat = 0xF000000000000008 - stackLimit := by
  have hconst : nonVacHighRsp0.toNat = 0xF000000000000008 := rfl
  have hst : stackLimit % 2 ^ 64 = stackLimit := Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, hst, hconst]
  have hmod : 2 ^ 64 - stackLimit + 0xF000000000000008 =
      2 ^ 64 + (0xF000000000000008 - stackLimit) := by omega
  rw [hmod, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem rangesDisjointB_highStack {r : MemRange} {stackLimit : Nat}
    (h1 : r.1.toNat < 2 ^ 62) (h2 : r.2.toNat < 2 ^ 62) (hlim : stackLimit ≤ 2 ^ 60) :
    rangesDisjointB r (stackRange nonVacHighRsp0 stackLimit) = true := by
  unfold rangesDisjointB stackRange
  by_cases hz : r.2 = 0#64
  · simp [hz]
  · have hnz : r.2.toNat ≠ 0 := fun h => hz (BitVec.eq_of_toNat_eq (by simpa using h))
    have hsub1 : (r.2 - 1#64).toNat = r.2.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp; omega
    have hadd : (r.1 + (r.2 - 1#64)).toNat = r.1.toNat + (r.2.toNat - 1) := by
      rw [BitVec.toNat_add, hsub1, Nat.mod_eq_of_lt (by omega)]
    have hsr := highRsp0_sub_toNat hlim
    simp only [Bool.or_eq_true, BitVec.ult, decide_eq_true_eq]
    left; right
    rw [hadd, hsr]
    omega

theorem stackMemDisjoint_highStack {readable writable : List MemRange} {stackLimit : Nat}
    (hlim : stackLimit ≤ 2 ^ 60)
    (hr : ∀ r ∈ readable, r.1.toNat < 2 ^ 62 ∧ r.2.toNat < 2 ^ 62)
    (hw : ∀ r ∈ writable, r.1.toNat < 2 ^ 62 ∧ r.2.toNat < 2 ^ 62) :
    StackMemDisjoint nonVacHighRsp0 stackLimit readable writable := by
  have hconst : nonVacHighRsp0.toNat = 0xF000000000000008 := rfl
  refine ⟨by omega, by omega, ?_, ?_, ?_⟩
  · apply (noWrapB_iff_add_lt _).mpr
    right
    unfold stackRange
    dsimp only
    rw [highRsp0_sub_toNat hlim, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro r hmem
    rcases hr r hmem with ⟨h1, h2⟩
    exact ⟨noWrapB_of_lt_2_62 h1 h2, rangesDisjointB_highStack h1 h2 hlim⟩
  · intro r hmem
    rcases hw r hmem with ⟨h1, h2⟩
    exact ⟨noWrapB_of_lt_2_62 h1 h2, rangesDisjointB_highStack h1 h2 hlim⟩

/-- Whether argument index `i` is used as a memory pointer base in `pre : EntryExtentPre`. -/
def epIsPtrArg (pre : EntryExtentPre) (i : Nat) : Bool :=
  pre.readableConst.any (fun p => p.1 == i) ||
  pre.writableConst.any (fun p => p.1 == i) ||
  pre.readableSlices.any (fun s => s.1 == i) ||
  pre.readableTables.any (fun t => t.baseArgIdx == i)

/-- Tightened lower bound for argument `i` induced by `pre.argBounds`. -/
def epArgLo (pre : EntryExtentPre) (i : Nat) : Nat :=
  pre.argBounds.foldl (fun acc b => if b.1 == i then Nat.max acc b.2.1 else acc) 0

/-- Tightened upper bound for argument `i` induced by `pre.argBounds`, `readableSlices`,
`readableTables`, and `< 2^62` non-wrap headroom when `i` is a pointer argument. -/
def epArgHi (pre : EntryExtentPre) (i : Nat) : Nat :=
  let h0 := if epIsPtrArg pre i then 2 ^ 62 - 1 else 2 ^ 64 - 1
  let h1 := pre.argBounds.foldl (fun acc b => if b.1 == i then Nat.min acc b.2.2 else acc) h0
  let h2 := pre.readableSlices.foldl (fun acc s => if s.2.1 == i then Nat.min acc s.2.2 else acc) h1
  pre.readableTables.foldl (fun acc t => if t.maskArgIdx == i then Nat.min acc t.maxMask else acc) h2

/-- Concrete constructive witness value for argument `i ∈ {0, 1, 2, 3}` (prefers distinct
non-overlapping concrete addresses `0x100000 * (i + 1)` for pointer arguments whenever admitted). -/
def epWitnessArgVal (pre : EntryExtentPre) (i : Nat) : Nat :=
  let lo := epArgLo pre i
  let hi := epArgHi pre i
  let pref := (i + 1) * 0x100000
  if epIsPtrArg pre i && decide (lo ≤ pref) && decide (pref ≤ hi) then pref else lo

/-- **Decidable Constructive Non-Vacuity Checker (`checkEntryExtentPreSat`)**:
Checks that every `readableConst`, `writableConst`, `readableSlices`, `readableTables`, and
`argBounds` clause in `pre : EntryExtentPre` is mutually consistent and realizable without
64-bit pointer wraparound or conflicting bounds! -/
def checkEntryExtentPreSat (pre : EntryExtentPre) : Bool :=
  pre.readableConst.all (fun p => decide (p.2 < 2 ^ 62)) &&
  pre.writableConst.all (fun p => decide (p.2 < 2 ^ 62)) &&
  pre.readableSlices.all (fun s => decide (s.2.2 < 2 ^ 62)) &&
  pre.readableTables.all (fun t =>
    decide (t.strideShift < 30) && decide ((t.maxMask + 1) * (2 ^ t.strideShift) < 2 ^ 62)) &&
  pre.argBounds.all (fun b =>
    decide (b.2.1 ≤ b.2.2) && (decide (b.1 < 4) || decide (b.2.1 == 0))) &&
  decide (epArgLo pre 0 ≤ epArgHi pre 0) &&
  decide (epArgLo pre 1 ≤ epArgHi pre 1) &&
  decide (epArgLo pre 2 ≤ epArgHi pre 2) &&
  decide (epArgLo pre 3 ≤ epArgHi pre 3)

private theorem epWitnessArgVal_bounds {pre : EntryExtentPre} {i : Nat}
    (hle : epArgLo pre i ≤ epArgHi pre i) :
    epArgLo pre i ≤ epWitnessArgVal pre i ∧ epWitnessArgVal pre i ≤ epArgHi pre i := by
  dsimp only [epWitnessArgVal]
  by_cases hcond : (epIsPtrArg pre i && decide (epArgLo pre i ≤ (i + 1) * 0x100000) &&
      decide ((i + 1) * 0x100000 ≤ epArgHi pre i)) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    exact ⟨hcond.1.2, hcond.2⟩
  · simp only [hcond]
    exact ⟨Nat.le_refl _, hle⟩

private theorem epArgHi_le_init (pre : EntryExtentPre) (i : Nat) :
    epArgHi pre i ≤ (if epIsPtrArg pre i then 2 ^ 62 - 1 else 2 ^ 64 - 1) := by
  unfold epArgHi
  exact Nat.le_trans (foldl_min_le _ _ _ _)
    (Nat.le_trans (foldl_min_le _ _ _ _) (foldl_min_le _ _ _ _))

private theorem epArgHi_le_2_64 (pre : EntryExtentPre) (i : Nat) :
    epArgHi pre i < 2 ^ 64 := by
  have h := epArgHi_le_init pre i
  split at h <;> omega

private theorem epArgHi_ptr_lt (pre : EntryExtentPre) (i : Nat) (hptr : epIsPtrArg pre i = true) :
    epArgHi pre i < 2 ^ 62 := by
  have h := epArgHi_le_init pre i
  rw [hptr] at h; simp only [↓reduceIte] at h; omega

private theorem epArgLo_ge_bound {pre : EntryExtentPre} {b : Nat × Nat × Nat}
    (hb : b ∈ pre.argBounds) : b.2.1 ≤ epArgLo pre b.1 :=
  foldl_max_mem pre.argBounds (fun x => x.1 == b.1) (fun x => x.2.1) 0 hb (beq_self_eq_true _)

private theorem epArgHi_le_bound {pre : EntryExtentPre} {b : Nat × Nat × Nat}
    (hb : b ∈ pre.argBounds) : epArgHi pre b.1 ≤ b.2.2 := by
  unfold epArgHi
  exact Nat.le_trans (foldl_min_le _ _ _ _)
    (Nat.le_trans (foldl_min_le _ _ _ _)
      (foldl_min_mem pre.argBounds (fun x => x.1 == b.1) (fun x => x.2.2) _ hb (beq_self_eq_true _)))

private theorem epArgHi_le_slice {pre : EntryExtentPre} {s : Nat × Nat × Nat}
    (hs : s ∈ pre.readableSlices) : epArgHi pre s.2.1 ≤ s.2.2 := by
  unfold epArgHi
  exact Nat.le_trans (foldl_min_le _ _ _ _)
    (foldl_min_mem pre.readableSlices (fun x => x.2.1 == s.2.1) (fun x => x.2.2) _ hs (beq_self_eq_true _))

private theorem epArgHi_le_table {pre : EntryExtentPre} {t : TableExtentSpec}
    (ht : t ∈ pre.readableTables) : epArgHi pre t.maskArgIdx ≤ t.maxMask := by
  unfold epArgHi
  exact foldl_min_mem pre.readableTables (fun x => x.maskArgIdx == t.maskArgIdx) (fun x => x.maxMask) _ ht (beq_self_eq_true _)

private theorem ep_argAt4_toNat (pre : EntryExtentPre)
    (h0 : epArgLo pre 0 ≤ epArgHi pre 0) (h1 : epArgLo pre 1 ≤ epArgHi pre 1)
    (h2 : epArgLo pre 2 ≤ epArgHi pre 2) (h3 : epArgLo pre 3 ≤ epArgHi pre 3)
    (idx : Nat) :
    (argAt4 (BitVec.ofNat 64 (epWitnessArgVal pre 0)) (BitVec.ofNat 64 (epWitnessArgVal pre 1))
            (BitVec.ofNat 64 (epWitnessArgVal pre 2)) (BitVec.ofNat 64 (epWitnessArgVal pre 3)) idx).toNat =
    if idx < 4 then epWitnessArgVal pre idx else 0 := by
  match idx with
  | 0 =>
    have hlt : epWitnessArgVal pre 0 < 2 ^ 64 := Nat.lt_of_le_of_lt (epWitnessArgVal_bounds h0).2 (epArgHi_le_2_64 pre 0)
    simp [argAt4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  | 1 =>
    have hlt : epWitnessArgVal pre 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (epWitnessArgVal_bounds h1).2 (epArgHi_le_2_64 pre 1)
    simp [argAt4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  | 2 =>
    have hlt : epWitnessArgVal pre 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (epWitnessArgVal_bounds h2).2 (epArgHi_le_2_64 pre 2)
    simp [argAt4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  | 3 =>
    have hlt : epWitnessArgVal pre 3 < 2 ^ 64 := Nat.lt_of_le_of_lt (epWitnessArgVal_bounds h3).2 (epArgHi_le_2_64 pre 3)
    simp [argAt4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  | n + 4 => simp [argAt4, show ¬(n + 4 < 4) by omega]

private theorem ep_ptr_toNat_lt {pre : EntryExtentPre}
    (h0 : epArgLo pre 0 ≤ epArgHi pre 0) (h1 : epArgLo pre 1 ≤ epArgHi pre 1)
    (h2 : epArgLo pre 2 ≤ epArgHi pre 2) (h3 : epArgLo pre 3 ≤ epArgHi pre 3)
    {idx : Nat} (hptr : epIsPtrArg pre idx = true) :
    (argAt4 (BitVec.ofNat 64 (epWitnessArgVal pre 0)) (BitVec.ofNat 64 (epWitnessArgVal pre 1))
            (BitVec.ofNat 64 (epWitnessArgVal pre 2)) (BitVec.ofNat 64 (epWitnessArgVal pre 3)) idx).toNat < 2 ^ 62 := by
  rw [ep_argAt4_toNat pre h0 h1 h2 h3 idx]
  match idx with
  | 0 => exact Nat.lt_of_le_of_lt (epWitnessArgVal_bounds h0).2 (epArgHi_ptr_lt pre 0 hptr)
  | 1 => exact Nat.lt_of_le_of_lt (epWitnessArgVal_bounds h1).2 (epArgHi_ptr_lt pre 1 hptr)
  | 2 => exact Nat.lt_of_le_of_lt (epWitnessArgVal_bounds h2).2 (epArgHi_ptr_lt pre 2 hptr)
  | 3 => exact Nat.lt_of_le_of_lt (epWitnessArgVal_bounds h3).2 (epArgHi_ptr_lt pre 3 hptr)
  | n + 4 => simp [show ¬(n + 4 < 4) by omega]

private theorem readU64_zero_mem_pub (addr : BitVec 64) : readU64 (fun _ => 0) addr = 0#64 := by
  simp [readU64]

/-- **Full Constructive Non-Vacuity Theorem (`checkEntryExtentPreSat_sound_full`)**:
Whenever `checkEntryExtentPreSat pre = true` (discharged by `rfl`!), constructively produces
a concrete aligned (`rsp0 % 16 = 8`), stack-disjoint (`StackMemDisjoint` for any
`stackLimit ≤ 2^60`), non-wrapping machine state satisfying `EntryPreSat pre init writable`! -/
theorem checkEntryExtentPreSat_sound_full
    (pre : EntryExtentPre) (stackLimit : Nat) (hstack : stackLimit ≤ 2 ^ 60)
    (h : checkEntryExtentPreSat pre = true) :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 stackLimit init.readable writable ∧
      EntryPreSat pre init writable := by
  unfold checkEntryExtentPreSat at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hrc, hwc⟩, hsl⟩, htbl⟩, hab⟩, h0⟩, h1⟩, h2⟩, h3⟩
  let a0 := BitVec.ofNat 64 (epWitnessArgVal pre 0)
  let a1 := BitVec.ofNat 64 (epWitnessArgVal pre 1)
  let a2 := BitVec.ofNat 64 (epWitnessArgVal pre 2)
  let a3 := BitVec.ofNat 64 (epWitnessArgVal pre 3)
  let writable : List MemRange :=
    pre.writableConst.map (fun p => (argAt4 a0 a1 a2 a3 p.1, BitVec.ofNat 64 p.2))
  let readable : List MemRange :=
    pre.readableConst.map (fun p => (argAt4 a0 a1 a2 a3 p.1, BitVec.ofNat 64 p.2)) ++
    pre.readableSlices.map (fun s => (argAt4 a0 a1 a2 a3 s.1, argAt4 a0 a1 a2 a3 s.2.1)) ++
    pre.readableTables.map (fun t =>
      (argAt4 a0 a1 a2 a3 t.baseArgIdx,
       BitVec.ofNat 64 (((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * (2 ^ t.strideShift))))
  let init : MemAbiInitState :=
    { rdi := a0, rsi := a1, rdx := a2, rcx := a3,
      rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
      rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
      rsp0 := nonVacHighRsp0, retAddr := 0x400000#64,
      zf0 := none, sf0 := none, of0 := none, cf0 := none,
      mem0 := fun _ => 0, readable := readable }
  have harg_le_hi : ∀ idx, (argAt4 a0 a1 a2 a3 idx).toNat ≤ epArgHi pre idx ∨ idx ≥ 4 := by
    intro idx
    rw [ep_argAt4_toNat pre h0 h1 h2 h3 idx]
    match idx with
    | 0 => exact Or.inl (epWitnessArgVal_bounds h0).2
    | 1 => exact Or.inl (epWitnessArgVal_bounds h1).2
    | 2 => exact Or.inl (epWitnessArgVal_bounds h2).2
    | 3 => exact Or.inl (epWitnessArgVal_bounds h3).2
    | _ + 4 => exact Or.inr (by omega)
  have hslice_len : ∀ s ∈ pre.readableSlices, (argAt4 a0 a1 a2 a3 s.2.1).toNat ≤ s.2.2 := by
    intro s hs
    rcases harg_le_hi s.2.1 with hle | hge
    · exact Nat.le_trans hle (epArgHi_le_slice hs)
    · rw [ep_argAt4_toNat pre h0 h1 h2 h3 s.2.1]; simp [show ¬(s.2.1 < 4) by omega]
  have htbl_mask : ∀ t ∈ pre.readableTables, (argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat ≤ t.maxMask := by
    intro t ht
    rcases harg_le_hi t.maskArgIdx with hle | hge
    · exact Nat.le_trans hle (epArgHi_le_table ht)
    · rw [ep_argAt4_toNat pre h0 h1 h2 h3 t.maskArgIdx]; simp [show ¬(t.maskArgIdx < 4) by omega]
  have hw_lt : ∀ r ∈ writable, r.1.toNat < 2 ^ 62 ∧ r.2.toNat < 2 ^ 62 := by
    intro r hr
    rcases List.mem_map.mp hr with ⟨p, hp, rfl⟩
    have hptr : epIsPtrArg pre p.1 = true := by
      unfold epIsPtrArg; simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
      left; left; right; exact ⟨p, hp, rfl⟩
    have hsz : p.2 < 2 ^ 62 := hwc p hp
    refine ⟨ep_ptr_toNat_lt h0 h1 h2 h3 hptr, ?_⟩
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hsz
  have hr_lt : ∀ r ∈ readable, r.1.toNat < 2 ^ 62 ∧ r.2.toNat < 2 ^ 62 := by
    intro r hr
    simp only [readable, List.mem_append, List.mem_map] at hr
    rcases hr with (⟨p, hp, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨t, ht, rfl⟩
    · have hptr : epIsPtrArg pre p.1 = true := by
        unfold epIsPtrArg; simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        left; left; left; exact ⟨p, hp, rfl⟩
      have hsz : p.2 < 2 ^ 62 := hrc p hp
      refine ⟨ep_ptr_toNat_lt h0 h1 h2 h3 hptr, ?_⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hsz
    · have hptr : epIsPtrArg pre s.1 = true := by
        unfold epIsPtrArg; simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        left; right; exact ⟨s, hs, rfl⟩
      have hlen_le := hslice_len s hs
      have hmax_lt : s.2.2 < 2 ^ 62 := hsl s hs
      exact ⟨ep_ptr_toNat_lt h0 h1 h2 h3 hptr, Nat.lt_of_le_of_lt hlen_le hmax_lt⟩
    · have hptr : epIsPtrArg pre t.baseArgIdx = true := by
        unfold epIsPtrArg; simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
        right; exact ⟨t, ht, rfl⟩
      have hm_le := htbl_mask t ht
      have hprod_lt : (t.maxMask + 1) * 2 ^ t.strideShift < 2 ^ 62 := (htbl t ht).2
      have hspan_lt : ((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift < 2 ^ 62 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.add_le_add_right hm_le 1)) hprod_lt
      refine ⟨ep_ptr_toNat_lt h0 h1 h2 h3 hptr, ?_⟩
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hspan_lt
  refine ⟨init, writable, nonVacHighRsp0_aligned, stackMemDisjoint_highStack hstack hr_lt hw_lt, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hmem : (argAt4 a0 a1 a2 a3 p.1, BitVec.ofNat 64 p.2) ∈ readable := by
      simp only [readable, List.mem_append, List.mem_map]
      left; left; exact ⟨p, hp, rfl⟩
    rcases hr_lt _ hmem with ⟨h1', h2'⟩
    exact ⟨hrc p hp, spanInRanges_of_mem (noWrapB_of_lt_2_62 h1' h2') hmem⟩
  · intro p hp
    have hmem : (argAt4 a0 a1 a2 a3 p.1, BitVec.ofNat 64 p.2) ∈ writable :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    rcases hw_lt _ hmem with ⟨h1', h2'⟩
    exact ⟨hwc p hp, noWrapB_of_lt_2_62 h1' h2', hmem⟩
  · intro s hs
    have hmem : (argAt4 a0 a1 a2 a3 s.1, argAt4 a0 a1 a2 a3 s.2.1) ∈ readable := by
      simp only [readable, List.mem_append, List.mem_map]
      left; right; exact ⟨s, hs, rfl⟩
    rcases hr_lt _ hmem with ⟨h1', h2'⟩
    exact ⟨hsl s hs, hslice_len s hs, spanInRanges_of_mem (noWrapB_of_lt_2_62 h1' h2') hmem⟩
  · intro t ht
    have hmem : (argAt4 a0 a1 a2 a3 t.baseArgIdx,
        BitVec.ofNat 64 (((argAt4 a0 a1 a2 a3 t.maskArgIdx).toNat + 1) * 2 ^ t.strideShift)) ∈ readable := by
      simp only [readable, List.mem_append, List.mem_map]
      right; exact ⟨t, ht, rfl⟩
    rcases hr_lt _ hmem with ⟨h1', h2'⟩
    refine ⟨(htbl t ht).1, htbl_mask t ht, (htbl t ht).2,
      spanInRanges_of_mem (noWrapB_of_lt_2_62 h1' h2') hmem, ?_⟩
    cases t.indirPtrOff <;> cases t.indirLenOff
    · trivial
    · trivial
    · trivial
    · intro idx _ _
      simp only [init, readU64_zero_mem_pub, spanInRanges]
      exact fun _ => ⟨by simp [noWrapB], Or.inl trivial⟩
  · intro b hb
    rcases hab b hb with ⟨hlo_hi, hidx_ok⟩
    rw [ep_argAt4_toNat pre h0 h1 h2 h3 b.1]
    rcases hidx_ok with hlt4 | hlo0
    · simp only [hlt4, ↓reduceIte]
      have hbounds : epArgLo pre b.1 ≤ epWitnessArgVal pre b.1 ∧ epWitnessArgVal pre b.1 ≤ epArgHi pre b.1 := by
        match hb1 : b.1 with
        | 0 => exact epWitnessArgVal_bounds h0
        | 1 => exact epWitnessArgVal_bounds h1
        | 2 => exact epWitnessArgVal_bounds h2
        | 3 => exact epWitnessArgVal_bounds h3
        | _ + 4 => omega
      exact ⟨Nat.le_trans (epArgLo_ge_bound hb) hbounds.1, Nat.le_trans hbounds.2 (epArgHi_le_bound hb)⟩
    · by_cases hlt4 : b.1 < 4
      · simp only [hlt4, ↓reduceIte]
        have hbounds : epArgLo pre b.1 ≤ epWitnessArgVal pre b.1 ∧ epWitnessArgVal pre b.1 ≤ epArgHi pre b.1 := by
          match hb1 : b.1 with
          | 0 => exact epWitnessArgVal_bounds h0
          | 1 => exact epWitnessArgVal_bounds h1
          | 2 => exact epWitnessArgVal_bounds h2
          | 3 => exact epWitnessArgVal_bounds h3
          | _ + 4 => omega
        exact ⟨Nat.le_trans (epArgLo_ge_bound hb) hbounds.1, Nat.le_trans hbounds.2 (epArgHi_le_bound hb)⟩
      · simp only [hlt4, ↓reduceIte]
        exact ⟨by omega, Nat.zero_le _⟩

/-- **Constructive Non-Vacuity Theorem (`checkEntryExtentPreSat_sound`)**:
Whenever `checkEntryExtentPreSat pre = true` (discharged by `rfl`!), `EntryPreSat pre` is
constructively inhabited (`∃ init writable, EntryPreSat pre init writable`)! -/
theorem checkEntryExtentPreSat_sound
    (pre : EntryExtentPre) (h : checkEntryExtentPreSat pre = true) :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      EntryPreSat pre init writable := by
  rcases checkEntryExtentPreSat_sound_full pre 4096 (by decide) h with ⟨init, writable, _, _, hpre⟩
  exact ⟨init, writable, hpre⟩

/-! ============================================================================
    SECTION 6: Litmus Demos (ZERO Bespoke Per-Function Lean!) & Negative Controls
    ============================================================================ -/

/-- Accumulator-based chunked reference emitter (`O(log N)` depth, `≤ 40 B` chunks, zero quadratic `++`). -/
def emitStmtChunksAcc (linkTable : List LinkEntry) :
    ScalarCallStmt → Nat → List (List UInt8) → List (List UInt8)
  | .nop, _, acc => acc
  | .setConst dst imm, _, acc => ([0x48, 0xb8] ++ u64le imm ++ storeSlotBytes .rax dst) :: acc
  | .copy dst src, _, acc => (loadSlotBytes .rax src ++ storeSlotBytes .rax dst) :: acc
  | .binOp op dst lhs rhs, _, acc =>
    (loadSlotBytes .rax lhs ++ loadSlotBytes .rcx rhs ++ binOpCoreBytes op ++ storeSlotBytes .rax dst) :: acc
  | .load w dst base idx, _, acc =>
    (loadSlotBytes .rdi base ++ loadSlotBytes .rcx idx ++ loadCoreBytes w ++ storeSlotBytes .rax dst) :: acc
  | .call dst calleeIdx _ args, pc, acc =>
    let argBs := marshalArgsBytes callArgRegs args
    let callPc := pc + argBs.length
    let targetOff := match linkTable[calleeIdx]? with | some e => e.targetOff | none => 0
    let disp : Int := (targetOff : Int) - ((callPc + 5 : Nat) : Int)
    (argBs ++ [0xe8] ++ i32le disp ++ storeSlotBytes .rax dst) :: acc
  | .ifNz cond t e, pc, acc =>
    let thenLen := stmtByteLen t
    let elseLen := stmtByteLen e
    let hdr := loadSlotBytes .rax cond ++ [0x48, 0x85, 0xc0, 0x0f, 0x84] ++ i32le (thenLen + 5 : Nat)
    let jmpBs := [0xe9] ++ i32le (elseLen : Nat)
    let accE := emitStmtChunksAcc linkTable e (pc + 17 + thenLen + 5) acc
    hdr :: emitStmtChunksAcc linkTable t (pc + 17) (jmpBs :: accE)
  | .forLoop countSlot iterSlot body, pc, acc =>
    let bodyLen := stmtByteLen body
    let hdr := [0x31, 0xc0] ++ storeSlotBytes .rax iterSlot ++
               loadSlotBytes .rax iterSlot ++ loadSlotBytes .rcx countSlot ++
               [0x48, 0x39, 0xc8, 0x0f, 0x83] ++ i32le (bodyLen + 24 : Nat)
    let backDisp : Int := -((bodyLen + 49 : Nat) : Int)
    let latch := loadSlotBytes .rax iterSlot ++ [0x48, 0xff, 0xc0] ++
                 storeSlotBytes .rax iterSlot ++ [0xe9] ++ i32le backDisp
    hdr :: emitStmtChunksAcc linkTable body (pc + 35) (latch :: acc)
  | .pair s1 s2, pc, acc =>
    emitStmtChunksAcc linkTable s1 pc (emitStmtChunksAcc linkTable s2 (pc + stmtByteLen s1) acc)

def emitProgChunks (prog : ScalarCallProg) (linkTable : List LinkEntry) : List (List UInt8) :=
  prologueBytes prog.frameBytes ::
    emitStmtChunksAcc linkTable prog.body 40 [epilogueBytes prog.retSlot prog.frameBytes]

def align16 (n : Nat) : Nat := ((n + 15) / 16) * 16

def progByteLen (prog : ScalarCallProg) : Nat :=
  40 + stmtByteLen prog.body + 17

/-- Build a contiguous linked `.text` image `[caller | INT3-align16 | callee0 | INT3-align16 | ...]`. -/
def buildLinkedImage (callerBytes : List UInt8) (callees : List (Nat × List UInt8)) : List UInt8 :=
  callees.foldl (fun img (off, bs) =>
    let pad := if img.length ≤ off then List.replicate (off - img.length) 0xCC else []
    img ++ pad ++ bs) callerBytes

/-! ### Demo 1: Bounded Open-Addressed KV Lookup Caller (`fnv1a_hash_u8` + `bytes_eq_avx512`) -/

/-- Bounded open-addressed KV lookup caller:
  `int64_t kv_lookup(const uint8_t *key_ptr, uint64_t key_len, const uint8_t *table_ptr, uint64_t table_mask)`
  Each 32-byte table slot at `table_ptr + (idx << 5)` holds:
  `[+0] entry_hash`, `[+8] entry_key_ptr`, `[+16] entry_key_len`, `[+24] entry_val`.
  Calls separately certified `fnv1a_hash_u8` (callee 0) and `bytes_eq_avx512` (callee 1),
  probing up to 8 linear-probe slots and returning `entry_val` on hit or `0xFFFFFFFFFFFFFFFF` (`-1`) on miss. -/
def kvLookupProg : ScalarCallProg :=
  -- Slots:
  -- 0: key_ptr, 1: key_len, 2: table_ptr, 3: table_mask
  -- 4: h (fnv1a), 5: found, 6: result, 7: idx, 8: maxProbes(8), 9: iter
  -- 10: c0(0), 11: c1(1), 12: c5(5), 13: c8(8), 14: c16(16), 15: c24(24)
  -- 16: notFound, 17: byteOff, 18: ep, 19: eh, 20: hashEq, 21: eklen, 22: lenEq
  -- 23: ekptr, 24: eq, 25: nextIdx
  { numSlots := 26,
    frameBytes := 208, -- 26 * 8 = 208, 208 % 16 = 0!
    retSlot := 6,
    body := seqStmts [
      .setConst 10 0#64,
      .setConst 11 1#64,
      .setConst 12 5#64,
      .setConst 13 8#64,
      .setConst 14 16#64,
      .setConst 15 24#64,
      .setConst 5 0#64,
      .setConst 6 0xffffffffffffffff#64,
      .setConst 8 8#64,
      .call 4 0 fnv1aHashU8DefaultHash [0, 1],
      .binOp .band 7 4 3,
      .forLoop 8 9 (seqStmts [
        .binOp .eq 16 5 10,
        .ifNz 16 (seqStmts [
          .binOp .shl 17 7 12,
          .binOp .add 18 2 17,
          .load .u64 19 18 10,
          .binOp .eq 20 19 4,
          .ifNz 20 (seqStmts [
            .load .u64 21 18 14,
            .binOp .eq 22 21 1,
            .ifNz 22 (seqStmts [
              .load .u64 23 18 13,
              .call 24 1 bytesEqAvx512DefaultHash [0, 23, 1],
              .ifNz 24 (seqStmts [
                .load .u64 6 18 15,
                .copy 5 11
              ]) .nop
            ]) .nop
          ]) .nop,
          .binOp .add 25 7 11,
          .binOp .band 7 25 3
        ]) .nop
      ])
    ] }

def kvLookupFnvOff   : Nat := align16 (progByteLen kvLookupProg)
def kvLookupMemEqOff : Nat := align16 (kvLookupFnvOff + 47)

def kvLookupLinks : List LinkEntry :=
  [ { targetOff := kvLookupFnvOff,   contract := fnv1aHashU8Contract fnv1aHashU8DefaultHash },
    { targetOff := kvLookupMemEqOff, contract := bytesEqAvx512Contract bytesEqAvx512DefaultHash } ]

def kvLookupChunks : List (List UInt8) := emitProgChunks kvLookupProg kvLookupLinks

/-- **Demo 1 Theorem (ONE LINE — ZERO bespoke per-function Lean!)**:
Certifies `kvLookupProg` result, frame, ABI, and static stack bound (`224 B`) solely from
`fnv1aHashU8Contract` and `bytesEqAvx512Contract`! -/
theorem kvLookup_caller_refines :
    CallerRefinesAbstract kvLookupProg kvLookupLinks kvLookupChunks.flatten :=
  validateScalarCallProg_sound kvLookupProg kvLookupLinks kvLookupChunks rfl

theorem kvLookup_static_stack_bound :
    staticStackBound kvLookupProg kvLookupLinks = 224 := rfl

def kvLookupLinkedCallees : List LinkedCallee :=
  [ { targetOff := kvLookupFnvOff,
      contract := fnv1aHashU8Contract fnv1aHashU8DefaultHash,
      calleeBytes := X86_64Fnv1aSem.fnv1aHashU8Bytes,
      execFn := execFnv1aCallee,
      peakStackFn := execFnv1aPeakStack,
      sound := fnv1a_hash_u8_callee_sound fnv1aHashU8DefaultHash },
    { targetOff := kvLookupMemEqOff,
      contract := bytesEqAvx512Contract bytesEqAvx512DefaultHash,
      calleeBytes := X86_64MemEqSem.bytesEqAvx512Bytes,
      execFn := execBytesEqCallee,
      peakStackFn := execBytesEqPeakStack,
      sound := bytes_eq_avx512_callee_sound bytesEqAvx512DefaultHash } ]

/-- Compositional concrete linked-binary theorem for Demo 1 (ZERO unfolding of leaf proofs,
universally quantified over ALL arbitrary `stackMem0 : Mem` and adversarial `havoc : Nat → CallerSavedHavoc`!). -/
theorem kvLookup_linked_binary_refines
    (linkedImage : List UInt8)
    (hlayout : LinkedImageLayout kvLookupChunks.flatten linkedImage kvLookupLinkedCallees)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 224 ≤ stackLimit)
    (hsafe : ProgSafe kvLookupProg kvLookupLinks
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let spec := evalScalarCallProg kvLookupProg kvLookupLinks init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary linkedImage kvLookupLinkedCallees havoc steps (initCallLinkState init writable stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 224 := by
  dsimp only
  intro havoc
  have hmap : kvLookupLinkedCallees.map LinkedCallee.toLinkEntry = kvLookupLinks := rfl
  have hwf : linkTableWellFormed (kvLookupLinkedCallees.map LinkedCallee.toLinkEntry) = true := by
    rw [hmap]; rfl
  have hfr : ∀ lc ∈ kvLookupLinkedCallees, CalleeFramePreserving lc.contract := by
    intro lc hlc
    simp only [kvLookupLinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl
    · exact fnv1a_frame_preserving _
    · exact bytesEq_frame_preserving _
  have hcal : CallerRefinesAbstract kvLookupProg (kvLookupLinkedCallees.map LinkedCallee.toLinkEntry)
      kvLookupChunks.flatten := by
    rw [hmap]; exact kvLookup_caller_refines
  have hst : staticStackBound kvLookupProg (kvLookupLinkedCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    rw [hmap, kvLookup_static_stack_bound]; exact hstack
  have hsf : ProgSafe kvLookupProg (kvLookupLinkedCallees.map LinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable := by
    rw [hmap]; exact hsafe
  have hres := compositional_call_link_sound kvLookupProg kvLookupLinkedCallees
    kvLookupChunks.flatten linkedImage hwf hlayout hcal hfr
    init writable stackLimit stackMem0 halign hst hsf havoc
  rw [hmap, kvLookup_static_stack_bound] at hres
  rcases hres with ⟨steps, post, hex, _, rest⟩
  exact ⟨steps, post, hex, rest⟩

/-! ### Demo 2: Unseen `>= 2 KB` Ethernet / IPv4 / TCP Header Validator (`rfc1071_cksum_u8`) -/

/-- Helper: emit big-endian u16 load from `[baseSlot + offSlot]` into `dstSlot` using scratch `tmpSlot`. -/
private def loadU16Be (dst base off offPlus1 tmp1 tmp2 c8 : Nat) : ScalarCallStmt :=
  seqStmts [
    .load .u8 tmp1 base off,
    .binOp .shl tmp1 tmp1 c8,
    .load .u8 tmp2 base offPlus1,
    .binOp .bor dst tmp1 tmp2
  ]

/-- Real `>= 2 KB` Ethernet / IPv4 / TCP L2+L3+L4 packet header validator calling
separately certified `rfc1071_cksum_u8` TWICE (IPv4 header + TCP segment with pseudo-header):
  `int64_t net_hdr_validate(const uint8_t *pkt, uint64_t pkt_len, uint64_t expected_dport, uint64_t req_flags)`
  Returns `tcp_payload_len >= 0` on valid packet, or negative error code `-1 .. -13` on rejection:
  - `-1` : `pkt_len < 54` (truncated Ethernet+IPv4+TCP)
  - `-2` : `pkt_len > 65535` (oversized)
  - `-3` : all-zero destination MAC or multicast source MAC
  - `-4` : EtherType ≠ `0x0800` (non-IPv4)
  - `-5` : IPv4 version ≠ 4 or IHL < 5 or `14 + ihl_bytes + 20 > pkt_len`
  - `-6` : IPv4 `total_len < ihl_bytes + 20` or `14 + total_len > pkt_len`
  - `-7` : IPv4 fragmented (`(flags_frag & 0x3FFF) != 0`)
  - `-8` : IPv4 `ttl == 0` or `proto != 6` (TCP)
  - `-9` : IPv4 header checksum (`rfc1071_cksum_u8(pkt+14, ihl_bytes, 0)`) ≠ 0
  - `-10`: TCP `src_port == 0` or `dst_port == 0` or `expected_dport` mismatch
  - `-11`: TCP `data_offset < 20` or `data_offset > tcp_len` or reserved bits ≠ 0
  - `-12`: illegal TCP flag combination (Null, SYN+FIN, SYN+RST, FIN+RST, Xmas) or `req_flags` unmet
  - `-13`: TCP checksum (`rfc1071_cksum_u8(pkt+tcp_off, tcp_len, pseudo_sum)`) ≠ 0 -/
def netHdrValidate2kbProg : ScalarCallProg :=
  -- Slots 0..3: pkt_ptr, pkt_len, expected_dport, req_flags
  -- Slot 4: result, Slot 5: ok (1 while still valid)
  -- Constants slots 6..19:
  -- 6: c0, 7: c1, 8: c2, 9: c4, 10: c6, 11: c8, 12: c14, 13: c20, 14: c54, 15: c65535
  -- 16: c0800, 17: c0f, 18: c3fff, 19: c_tmp_const
  -- Working slots 20..47:
  { numSlots := 48,
    frameBytes := 384, -- 48 * 8 = 384, 384 % 16 = 0!
    retSlot := 4,
    body := seqStmts [
      -- Initialize constants & result
      .setConst 4 0#64,
      .setConst 5 1#64,
      .setConst 6 0#64,
      .setConst 7 1#64,
      .setConst 8 2#64,
      .setConst 9 4#64,
      .setConst 10 6#64,
      .setConst 11 8#64,
      .setConst 12 14#64,
      .setConst 13 20#64,
      .setConst 14 54#64,
      .setConst 15 65535#64,
      .setConst 16 0x0800#64,
      .setConst 17 0x0f#64,
      .setConst 18 0x3fff#64,
      .setConst 26 0#64,
      .setConst 27 0#64,
      .setConst 29 0#64,
      .setConst 32 0#64,
      .setConst 35 0#64,
      -- Step 1: pkt_len >= 54
      .binOp .ult 20 1 14,
      .ifNz 20 (seqStmts [.setConst 4 0xffffffffffffffff#64, .copy 5 6]) .nop,
      -- Step 2: pkt_len <= 65535
      .ifNz 5 (seqStmts [
        .binOp .ult 20 15 1,
        .ifNz 20 (seqStmts [.setConst 4 0xfffffffffffffffe#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 3: Ethernet dst MAC != 00:00:00:00:00:00 and src MAC unicast ((b6 & 1) == 0)
      .ifNz 5 (seqStmts [
        .setConst 21 0#64, .load .u8 22 0 21,
        .setConst 21 1#64, .load .u8 23 0 21, .binOp .bor 22 22 23,
        .setConst 21 2#64, .load .u8 23 0 21, .binOp .bor 22 22 23,
        .setConst 21 3#64, .load .u8 23 0 21, .binOp .bor 22 22 23,
        .setConst 21 4#64, .load .u8 23 0 21, .binOp .bor 22 22 23,
        .setConst 21 5#64, .load .u8 23 0 21, .binOp .bor 22 22 23,
        .binOp .eq 24 22 6,
        .load .u8 25 0 10, .binOp .band 25 25 7,
        .binOp .bor 24 24 25,
        .ifNz 24 (seqStmts [.setConst 4 0xfffffffffffffffd#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 4: Ethernet EtherType == 0x0800
      .ifNz 5 (seqStmts [
        .setConst 21 12#64, .setConst 22 13#64,
        loadU16Be 23 0 21 22 24 25 11,
        .binOp .ne 24 23 16,
        .ifNz 24 (seqStmts [.setConst 4 0xfffffffffffffffc#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 5: IPv4 version == 4, IHL >= 5, ihl_bytes = ihl << 2, 14 + ihl_bytes + 20 <= pkt_len
      .ifNz 5 (seqStmts [
        .load .u8 21 0 12,          -- byte[14]: ver/ihl
        .binOp .shr 22 21 9,        -- ver = b >> 4
        .binOp .ne 23 22 9,         -- ver != 4
        .binOp .band 24 21 17,      -- ihl = b & 0xF
        .setConst 19 5#64,
        .binOp .ult 25 24 19,       -- ihl < 5
        .binOp .bor 23 23 25,
        .binOp .shl 26 24 8,        -- slot 26 = ihl_bytes = ihl << 2
        .binOp .add 27 12 26,       -- slot 27 = tcp_off = 14 + ihl_bytes
        .binOp .add 28 27 13,       -- 14 + ihl_bytes + 20
        .binOp .ult 25 1 28,        -- pkt_len < 14 + ihl_bytes + 20
        .binOp .bor 23 23 25,
        .ifNz 23 (seqStmts [.setConst 4 0xfffffffffffffffb#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 6: IPv4 total_len >= ihl_bytes + 20 and 14 + total_len <= pkt_len
      .ifNz 5 (seqStmts [
        .setConst 21 16#64, .setConst 22 17#64,
        loadU16Be 29 0 21 22 24 25 11, -- slot 29 = total_len
        .binOp .add 23 26 13,          -- ihl_bytes + 20
        .binOp .ult 24 29 23,          -- total_len < ihl_bytes + 20
        .binOp .add 25 12 29,          -- 14 + total_len
        .binOp .ult 23 1 25,           -- pkt_len < 14 + total_len
        .binOp .bor 24 24 23,
        .ifNz 24 (seqStmts [.setConst 4 0xfffffffffffffffa#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 7: IPv4 non-fragmented ((flags_frag & 0x3FFF) == 0)
      .ifNz 5 (seqStmts [
        .setConst 21 20#64, .setConst 22 21#64,
        loadU16Be 23 0 21 22 24 25 11,
        .binOp .band 23 23 18,
        .ifNz 23 (seqStmts [.setConst 4 0xfffffffffffffff9#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 8: IPv4 TTL > 0 and Protocol == 6 (TCP)
      .ifNz 5 (seqStmts [
        .setConst 21 22#64, .load .u8 22 0 21, -- TTL
        .binOp .eq 23 22 6,
        .setConst 21 23#64, .load .u8 24 0 21, -- Proto
        .binOp .ne 25 24 10,
        .binOp .bor 23 23 25,
        .ifNz 23 (seqStmts [.setConst 4 0xfffffffffffffff8#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 9: CALL #1 — IPv4 Header Checksum via separately certified `rfc1071_cksum_u8`!
      .ifNz 5 (seqStmts [
        .binOp .add 30 0 12, -- slot 30 = pkt + 14
        .call 31 0 rfc1071CksumU8DefaultHash [30, 26, 6],
        .ifNz 31 (seqStmts [.setConst 4 0xfffffffffffffff7#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 10: TCP src_port != 0, dst_port != 0, optional expected_dport match
      .ifNz 5 (seqStmts [
        .binOp .sub 32 29 26,          -- slot 32 = tcp_len = total_len - ihl_bytes
        .binOp .add 21 27 7,           -- tcp_off + 1
        loadU16Be 33 0 27 21 24 25 11, -- slot 33 = src_port
        .binOp .add 21 27 8,           -- tcp_off + 2
        .setConst 19 3#64, .binOp .add 22 27 19, -- tcp_off + 3
        loadU16Be 34 0 21 22 24 25 11, -- slot 34 = dst_port
        .binOp .eq 23 33 6,
        .binOp .eq 24 34 6,
        .binOp .bor 23 23 24,
        .ifNz 2 (seqStmts [
          .binOp .ne 24 34 2,
          .binOp .bor 23 23 24
        ]) .nop,
        .ifNz 23 (seqStmts [.setConst 4 0xfffffffffffffff6#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 11: TCP data offset >= 20, <= tcp_len, reserved bits (byte12 & 0x0E) == 0
      .ifNz 5 (seqStmts [
        .setConst 19 12#64, .binOp .add 21 27 19,
        .load .u8 22 0 21,             -- tcp[12]
        .binOp .shr 23 22 9,           -- doff_words
        .binOp .shl 35 23 8,           -- slot 35 = tcp_doff = doff_words << 2
        .binOp .ult 24 35 13,          -- tcp_doff < 20
        .binOp .ult 25 32 35,          -- tcp_len < tcp_doff
        .binOp .bor 24 24 25,
        .setConst 19 0x0e#64,
        .binOp .band 25 22 19,         -- reserved bits != 0
        .binOp .bor 24 24 25,
        .ifNz 24 (seqStmts [.setConst 4 0xfffffffffffffff5#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 12: TCP flags sanity (reject Null, SYN+FIN, SYN+RST, FIN+RST, Xmas, unmet req_flags)
      .ifNz 5 (seqStmts [
        .setConst 19 13#64, .binOp .add 21 27 19,
        .load .u8 36 0 21,             -- slot 36 = tcp_flags
        .binOp .eq 23 36 6,            -- Null scan (flags == 0)
        .setConst 19 3#64, .binOp .band 24 36 19, .binOp .eq 25 24 19, .binOp .bor 23 23 25, -- SYN+FIN
        .setConst 19 6#64, .binOp .band 24 36 19, .binOp .eq 25 24 19, .binOp .bor 23 23 25, -- SYN+RST
        .setConst 19 5#64, .binOp .band 24 36 19, .binOp .eq 25 24 19, .binOp .bor 23 23 25, -- FIN+RST
        .setConst 19 0x29#64, .binOp .band 24 36 19, .binOp .eq 25 24 19, .binOp .bor 23 23 25, -- Xmas
        .ifNz 3 (seqStmts [
          .binOp .band 24 36 3,
          .binOp .ne 25 24 3,
          .binOp .bor 23 23 25
        ]) .nop,
        .ifNz 23 (seqStmts [.setConst 4 0xfffffffffffffff4#64, .copy 5 6]) .nop
      ]) .nop,
      -- Step 13 & 14: IPv4/TCP pseudo-header sum + CALL #2 to `rfc1071_cksum_u8`!
      .ifNz 5 (seqStmts [
        .setConst 21 26#64, .setConst 22 27#64, loadU16Be 37 0 21 22 24 25 11, -- src_ip hi
        .setConst 21 28#64, .setConst 22 29#64, loadU16Be 38 0 21 22 24 25 11, -- src_ip lo
        .setConst 21 30#64, .setConst 22 31#64, loadU16Be 39 0 21 22 24 25 11, -- dst_ip hi
        .setConst 21 32#64, .setConst 22 33#64, loadU16Be 40 0 21 22 24 25 11, -- dst_ip lo
        .binOp .add 41 37 38,
        .binOp .add 41 41 39,
        .binOp .add 41 41 40,
        .binOp .add 41 41 10,          -- + proto (6)
        .binOp .add 41 41 32,          -- + tcp_len (slot 41 = pseudo_sum < 2^19 < 2^32!)
        .binOp .add 42 0 27,           -- slot 42 = pkt + tcp_off
        .call 43 0 rfc1071CksumU8DefaultHash [42, 32, 41],
        .ifNz 43 (seqStmts [.setConst 4 0xfffffffffffffff3#64, .copy 5 6]) (seqStmts [
          -- Valid packet: return tcp_payload_len = tcp_len - tcp_doff!
          .binOp .sub 4 32 35
        ])
      ]) .nop
    ] }

def netHdrCksumOff : Nat := align16 (progByteLen netHdrValidate2kbProg)

def netHdrValidate2kbLinks : List LinkEntry :=
  [ { targetOff := netHdrCksumOff, contract := rfc1071CksumU8Contract rfc1071CksumU8DefaultHash } ]

def netHdrValidate2kbChunks : List (List UInt8) :=
  emitProgChunks netHdrValidate2kbProg netHdrValidate2kbLinks

/-- Confirm Demo 2 is genuinely `>= 2 KB` (`>= 2048` bytes) of x86_64 machine code! -/
theorem netHdrValidate2kb_ge_2kb : 2048 ≤ progByteLen netHdrValidate2kbProg := by decide

/-- **Demo 2 Theorem (ONE LINE — ZERO bespoke per-function Lean!)**:
Certifies the entire `>= 2 KB` Ethernet/IPv4/TCP validator solely from `rfc1071CksumU8Contract`! -/
theorem netHdrValidate2kb_caller_refines :
    CallerRefinesAbstract netHdrValidate2kbProg netHdrValidate2kbLinks netHdrValidate2kbChunks.flatten :=
  validateScalarCallProg_sound netHdrValidate2kbProg netHdrValidate2kbLinks netHdrValidate2kbChunks rfl

theorem netHdrValidate2kb_static_stack_bound :
    staticStackBound netHdrValidate2kbProg netHdrValidate2kbLinks = 400 := rfl

def netHdrLinkedCallees : List LinkedCallee :=
  [ { targetOff := netHdrCksumOff,
      contract := rfc1071CksumU8Contract rfc1071CksumU8DefaultHash,
      calleeBytes := X86_64CksumSem.rfc1071CksumBytes,
      execFn := execCksumCallee,
      peakStackFn := execCksumPeakStack,
      sound := rfc1071_cksum_u8_callee_sound rfc1071CksumU8DefaultHash } ]

theorem netHdrValidate2kb_linked_binary_refines
    (linkedImage : List UInt8)
    (hlayout : LinkedImageLayout netHdrValidate2kbChunks.flatten linkedImage netHdrLinkedCallees)
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 400 ≤ stackLimit)
    (hsafe : ProgSafe netHdrValidate2kbProg netHdrValidate2kbLinks
        init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable) :
    let spec := evalScalarCallProg netHdrValidate2kbProg netHdrValidate2kbLinks
      init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary linkedImage netHdrLinkedCallees havoc steps (initCallLinkState init writable stackLimit stackMem0) post ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 400 := by
  dsimp only
  intro havoc
  have hmap : netHdrLinkedCallees.map LinkedCallee.toLinkEntry = netHdrValidate2kbLinks := rfl
  have hwf : linkTableWellFormed (netHdrLinkedCallees.map LinkedCallee.toLinkEntry) = true := by
    rw [hmap]; rfl
  have hfr : ∀ lc ∈ netHdrLinkedCallees, CalleeFramePreserving lc.contract := by
    intro lc hlc
    simp only [netHdrLinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
    subst hlc
    exact rfc1071_frame_preserving _
  have hcal : CallerRefinesAbstract netHdrValidate2kbProg (netHdrLinkedCallees.map LinkedCallee.toLinkEntry)
      netHdrValidate2kbChunks.flatten := by
    rw [hmap]; exact netHdrValidate2kb_caller_refines
  have hst : staticStackBound netHdrValidate2kbProg (netHdrLinkedCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    rw [hmap, netHdrValidate2kb_static_stack_bound]; exact hstack
  have hsf : ProgSafe netHdrValidate2kbProg (netHdrLinkedCallees.map LinkedCallee.toLinkEntry)
      init.rdi init.rsi init.rdx init.rcx init.mem0 init.readable writable := by
    rw [hmap]; exact hsafe
  have hres := compositional_call_link_sound netHdrValidate2kbProg netHdrLinkedCallees
    netHdrValidate2kbChunks.flatten linkedImage hwf hlayout hcal hfr
    init writable stackLimit stackMem0 halign hst hsf havoc
  rw [hmap, netHdrValidate2kb_static_stack_bound] at hres
  rcases hres with ⟨steps, post, hex, _, rest⟩
  exact ⟨steps, post, hex, rest⟩

/-! ### Demo 3: Linear Scaling Sweep (`~512 B`, `~2 KB`, `~4 KB`) -/

private def oneMixRound : ScalarCallStmt :=
  seqStmts [
    .binOp .add 4 4 5,
    .binOp .bxor 4 4 7,
    .binOp .mul 4 4 8,
    .binOp .shr 6 4 9,
    .binOp .bxor 4 4 6
  ]

private def repeatStmtFuel : Nat → Nat → ScalarCallStmt → ScalarCallStmt
  | 0, _, _ => .nop
  | _, 0, _ => .nop
  | _, 1, s => s
  | fuel + 1, n, s =>
    let half := n / 2
    .pair (repeatStmtFuel fuel half s) (repeatStmtFuel fuel (n - half) s)

private def repeatStmt (n : Nat) (s : ScalarCallStmt) : ScalarCallStmt :=
  repeatStmtFuel 16 n s

/-- Parameterized caller generator for the `512 B` / `2 KB` / `4 KB` linear scaling sweep:
calls `fnv1a_hash_u8` + `rfc1071_cksum_u8` and mixes results across `nRounds` balanced rounds. -/
def mkScaleCallerProg (nRounds : Nat) : ScalarCallProg :=
  { numSlots := 10,
    frameBytes := 80, -- 10 * 8 = 80, 80 % 16 = 0
    retSlot := 4,
    body := .pair (seqStmts [
      .setConst 6 0#64,
      .setConst 7 0x9e3779b97f4a7c15#64,
      .setConst 8 0xbf58476d1ce4e5b9#64,
      .setConst 9 13#64,
      .call 4 0 fnv1aHashU8DefaultHash [0, 1],
      .call 5 1 rfc1071CksumU8DefaultHash [0, 1, 6]
    ]) (repeatStmt nRounds oneMixRound) }

def mkScaleLinks (p : ScalarCallProg) : List LinkEntry :=
  let o0 := align16 (progByteLen p)
  let o1 := align16 (o0 + 47)
  [ { targetOff := o0, contract := fnv1aHashU8Contract fnv1aHashU8DefaultHash },
    { targetOff := o1, contract := rfc1071CksumU8Contract rfc1071CksumU8DefaultHash } ]

def scale512bProg : ScalarCallProg := mkScaleCallerProg 3   -- 595 B
def scale2kbProg  : ScalarCallProg := mkScaleCallerProg 14  -- 2,091 B
def scale4kbProg  : ScalarCallProg := mkScaleCallerProg 29  -- 4,131 B

def scale512bLinks : List LinkEntry := mkScaleLinks scale512bProg
def scale2kbLinks  : List LinkEntry := mkScaleLinks scale2kbProg
def scale4kbLinks  : List LinkEntry := mkScaleLinks scale4kbProg

def scale512bChunks : List (List UInt8) := emitProgChunks scale512bProg scale512bLinks
def scale2kbChunks  : List (List UInt8) := emitProgChunks scale2kbProg scale2kbLinks
def scale4kbChunks  : List (List UInt8) := emitProgChunks scale4kbProg scale4kbLinks

theorem scale512b_size_ok : 512 ≤ progByteLen scale512bProg := by decide
theorem scale2kb_size_ok  : 2048 ≤ progByteLen scale2kbProg := by decide
theorem scale4kb_size_ok  : 4096 ≤ progByteLen scale4kbProg := by decide

theorem scale512b_caller_refines :
    CallerRefinesAbstract scale512bProg scale512bLinks scale512bChunks.flatten :=
  validateScalarCallProg_sound scale512bProg scale512bLinks scale512bChunks rfl

theorem scale2kb_caller_refines :
    CallerRefinesAbstract scale2kbProg scale2kbLinks scale2kbChunks.flatten :=
  validateScalarCallProg_sound scale2kbProg scale2kbLinks scale2kbChunks rfl

theorem scale4kb_caller_refines :
    CallerRefinesAbstract scale4kbProg scale4kbLinks scale4kbChunks.flatten :=
  validateScalarCallProg_sound scale4kbProg scale4kbLinks scale4kbChunks rfl

/-! ### Fail-Closed Negative Controls (ALL Machine-Proved!) -/

/-- Flip 1 bit in a chunk list at `(chunkIdx, byteIdx)`. -/
private def tamperChunkBit (chunks : List (List UInt8)) (cIdx bIdx : Nat) : List (List UInt8) :=
  chunks.mapIdx fun i ch =>
    if i == cIdx then ch.mapIdx fun j b => if j == bIdx then b ^^^ 1 else b
    else ch

/-- Negative Control 1: 1-bit tamper in `call rel32` displacement -> rejected fail-closed! -/
theorem neg_tampered_call_rel32 :
    validateScalarCallProg scale512bProg scale512bLinks (tamperChunkBit scale512bChunks 5 17) = false := rfl

/-- Negative Control 2: wrong callee BLAKE3 hash -> rejected fail-closed! -/
def wrongHashLinks : List LinkEntry :=
  [ { targetOff := kvLookupFnvOff,   contract := fnv1aHashU8Contract "0000000000000000000000000000000000000000000000000000000000000000" },
    { targetOff := kvLookupMemEqOff, contract := bytesEqAvx512Contract bytesEqAvx512DefaultHash } ]

theorem neg_wrong_callee_hash :
    validateScalarCallProg kvLookupProg wrongHashLinks kvLookupChunks = false := rfl

/-- Negative Control 3: callee arity mismatch -> rejected fail-closed! -/
def wrongArityProg : ScalarCallProg :=
  { numSlots := 4, frameBytes := 32, retSlot := 0,
    body := .call 0 0 fnv1aHashU8DefaultHash [0, 1, 2] } -- fnv1a has arity 2, not 3!

theorem neg_arity_mismatch :
    validateScalarCallProg wrongArityProg kvLookupLinks (emitProgChunks wrongArityProg kvLookupLinks) = false := rfl

/-- Negative Control 4: misaligned stack frame (`frameBytes % 16 ≠ 0`) -> rejected fail-closed! -/
def misalignedFrameProg : ScalarCallProg :=
  { numSlots := 4, frameBytes := 40, retSlot := 0, body := .nop }

theorem neg_misaligned_frame :
    validateScalarCallProg misalignedFrameProg [] (emitProgChunks misalignedFrameProg []) = false := rfl

/-- Negative Control 5: stack overflow at `call rel32` is blocked fail-closed (no valid step)! -/
theorem neg_stack_overflow_blocked (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) (st : CallLinkState) (disp : BitVec 32)
    (targetOff : Nat) (c : CalleeContract)
    (hdec : decodeCallLinkAt code st.pc = some (.callRel32 disp, 5))
    (htarget : (st.pc + 5 : Int) + disp.toInt = (targetOff : Int))
    (hlink : linkEnv (BitVec.ofNat 64 targetOff) = some c)
    (hoverflow : st.stackLimit < st.stackDepth + 8 + c.calleeStackBytes) :
    ¬ ∃ st', StepCallLink code linkEnv havoc st st' := by
  rintro ⟨st', hstep⟩
  cases hstep with
  | callRel32 _ hdec' htarget' hlink' _ hlim _ =>
    rw [hdec] at hdec'
    injection hdec' with hpair
    injection hpair with hdisp _
    cases hdisp
    have ht_eq : targetOff = _ := Int.ofNat.inj (htarget.symm.trans htarget')
    subst ht_eq
    rw [hlink] at hlink'
    injection hlink' with hc
    subst hc
    omega
  | _ => simp_all

/-- Negative Control 6: out-of-bounds `load` is blocked fail-closed (no valid step)! -/
theorem neg_oob_load_blocked (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) (st : CallLinkState) (w : LoadWidth) (ilen : Nat)
    (hdec : decodeCallLinkAt code st.pc = some (.loadMem w, ilen))
    (hoob : inAnyRangeSpanB (st.rdi + st.rcx) w.byteWidth st.readable = false) :
    ¬ ∃ st', StepCallLink code linkEnv havoc st st' := by
  rintro ⟨st', hstep⟩
  cases hstep with
  | loadMem _ hdec' hauth =>
    rw [hdec] at hdec'
    injection hdec' with hpair
    injection hpair with hw _
    cases hw
    rw [hoob] at hauth
    exact Bool.noConfusion hauth
  | _ => simp_all

/-- Negative Control 7: unlinked `call rel32` target (`linkEnv target = none`) is blocked fail-closed! -/
theorem neg_unlinked_call_blocked (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) (st : CallLinkState) (disp : BitVec 32)
    (hdec : decodeCallLinkAt code st.pc = some (.callRel32 disp, 5))
    (hunlinked : ∀ t : Nat, (st.pc + 5 : Int) + disp.toInt = (t : Int) →
      linkEnv (BitVec.ofNat 64 t) = none) :
    ¬ ∃ st', StepCallLink code linkEnv havoc st st' := by
  rintro ⟨st', hstep⟩
  cases hstep with
  | callRel32 _ hdec' htarget' hlink' _ _ _ =>
    rw [hdec] at hdec'
    injection hdec' with hpair
    injection hpair with hdisp _
    cases hdisp
    rw [hunlinked _ htarget'] at hlink'
    cases hlink'
  | _ => simp_all

/-- Negative Control 8: misaligned `rsp % 16 ≠ 0` at `call rel32` is blocked fail-closed! -/
theorem neg_misaligned_rsp_call_blocked (code : List UInt8) (linkEnv : LinkEnv)
    (havoc : Nat → CallerSavedHavoc) (st : CallLinkState) (disp : BitVec 32)
    (hdec : decodeCallLinkAt code st.pc = some (.callRel32 disp, 5))
    (hmis : st.rsp.toNat % 16 ≠ 0) :
    ¬ ∃ st', StepCallLink code linkEnv havoc st st' := by
  rintro ⟨st', hstep⟩
  cases hstep with
  | callRel32 _ _ _ _ halign _ _ => exact hmis halign
  | _ => simp_all

/-! ============================================================================
    SECTION 6B: NSSA-1.5 Hardened Concrete Linked-Binary Certifications,
                Reflective Safety Proofs (`rfl`), Multi-Level Compositional
                Closure (`D → A → B → C`), & Hardened Negative Controls
    ============================================================================ -/

/-- 8-element stride list length (8x shallower reduction depth for large callee byte lists!). -/
def fastListLen {α : Type} : List α → Nat
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: xs => 8 + fastListLen xs
  | _ :: xs => 1 + fastListLen xs
  | [] => 0

/-- Build chunked linked image `[callerChunks | 0xCC-pad | callee0 | 0xCC-pad | callee1 | ...]`
suitable for `O(N)` kernel validation by `validateLinkedBinary` (`rfl`!). -/
def buildLinkedImageChunks (callerChunks : List (List UInt8)) (callees : List LinkedCallee) :
    List (List UInt8) :=
  let callerLen := callerChunks.foldl (fun acc c => acc + fastListLen c) 0
  let rec go (pos : Nat) : List LinkedCallee → List (List UInt8)
    | [] => []
    | lc :: rest =>
      let pad := if pos ≤ lc.targetOff then List.replicate (lc.targetOff - pos) 0xCC else []
      pad :: lc.calleeBytes :: go (lc.targetOff + fastListLen lc.calleeBytes) rest
  callerChunks ++ go callerLen callees

/-! ### Hardened Demo 1: Concrete `kvLookupProg` (ZERO vacuous `LinkedImageLayout` or `ProgSafe`!) -/

def kvLookupEntryPre : EntryExtentPre :=
  { readableSlices := [(0, 1, 2 ^ 30 - 1)],
    readableTables := [{
      baseArgIdx := 2,
      maskArgIdx := 3,
      strideShift := 5,
      maxMask := 2 ^ 20 - 1,
      indirPtrOff := some 8,
      indirLenOff := some 16
    }] }

def kvLookupLinkedImageChunks : List (List UInt8) :=
  buildLinkedImageChunks kvLookupChunks kvLookupLinkedCallees

section HardenedDemos
set_option maxRecDepth 4096

theorem kvLookup_validate_linked :
    validateLinkedBinary kvLookupProg kvLookupLinkedCallees kvLookupChunks kvLookupLinkedImageChunks = true := rfl

theorem kvLookup_check_safe :
    checkProgSafe kvLookupProg (kvLookupLinkedCallees.map LinkedCallee.toLinkEntry) kvLookupEntryPre = true := rfl

/-- **Hardened Demo 1 Concrete Linked-Binary Theorem**:
Universally quantified over ALL adversarial `havoc : Nat → CallerSavedHavoc`!
Discharges BOTH `LinkedImageLayout` (`validateLinkedBinary = true` by `rfl`) AND `ProgSafe`
(`checkProgSafe = true` by `rfl`), enforcing `init.rsp0 % 16 = 8`, `StackMemDisjoint`, exact
`stepBound`, and `post.maxStackUsed ≤ 224` with ZERO vacuous hypotheses! -/
theorem kvLookup_concrete_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 224 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat kvLookupEntryPre init writable) :
    let spec := evalScalarCallProg kvLookupProg kvLookupLinks init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary kvLookupLinkedImageChunks.flatten kvLookupLinkedCallees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ stepBound kvLookupProg kvLookupLinks init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 224 := by
  dsimp only
  intro havoc
  have hmap : kvLookupLinkedCallees.map LinkedCallee.toLinkEntry = kvLookupLinks := rfl
  have hfr : ∀ lc ∈ kvLookupLinkedCallees, CalleeFramePreserving lc.contract := by
    intro lc hlc
    simp only [kvLookupLinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl
    · exact fnv1a_frame_preserving _
    · exact bytesEq_frame_preserving _
  have hst : staticStackBound kvLookupProg (kvLookupLinkedCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    rw [hmap, kvLookup_static_stack_bound]; exact hstack
  have hres := validateLinkedBinary_sound kvLookupProg kvLookupLinkedCallees kvLookupChunks kvLookupLinkedImageChunks
    kvLookup_validate_linked hfr init writable stackLimit stackMem0 halign hst hdisj
    (checkProgSafe_sound kvLookupProg _ kvLookupEntryPre kvLookup_check_safe init writable hpre) havoc
  rw [hmap, kvLookup_static_stack_bound] at hres
  exact hres

/-- **Hardened Demo 1 Inclusive Step & Stack Resource-Bounded Theorem (`kvLookup_inclusive_certified`)**:
Certifies `kvLookupProg` + concrete linked callees `fnv1a_hash_u8` and `bytes_eq_avx512` under
`ExecLinkedBinaryResource` with BOTH caller-only `callerStepBound` AND inclusive total step budget
`inclusiveStepBound` (charging real callee fuel + verifying real callee peak stack via non-vacuous
`lc.peakStackFn`), universally over ALL `stackMem0 : Mem` and adversarial `havoc : Nat → CallerSavedHavoc`! -/
theorem kvLookup_inclusive_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 224 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat kvLookupEntryPre init writable) :
    let spec := evalScalarCallProg kvLookupProg kvLookupLinks init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecLinkedBinaryResource kvLookupLinkedImageChunks.flatten kvLookupLinkedCallees havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ callerStepBound kvLookupProg kvLookupLinks init ∧
      totalSteps ≤ inclusiveStepBound kvLookupProg kvLookupLinkedCallees init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 224 := by
  dsimp only
  intro havoc
  have hmap : kvLookupLinkedCallees.map LinkedCallee.toLinkEntry = kvLookupLinks := rfl
  have hfr : ∀ lc ∈ kvLookupLinkedCallees, CalleeFramePreserving lc.contract := by
    intro lc hlc
    simp only [kvLookupLinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl
    · exact fnv1a_frame_preserving _
    · exact bytesEq_frame_preserving _
  have hresSound : ∀ lc ∈ kvLookupLinkedCallees,
      CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by
    intro lc hlc
    simp only [kvLookupLinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
    rcases hlc with rfl | rfl
    · exact fnv1a_hash_u8_resource_sound _
    · exact bytes_eq_avx512_resource_sound _
  have hst : staticStackBound kvLookupProg (kvLookupLinkedCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    rw [hmap, kvLookup_static_stack_bound]; exact hstack
  have hres := validateLinkedBinary_inclusive_sound kvLookupProg kvLookupLinkedCallees kvLookupChunks kvLookupLinkedImageChunks
    kvLookup_validate_linked hfr hresSound init writable stackLimit stackMem0 halign hst hdisj
    (checkProgSafe_sound kvLookupProg _ kvLookupEntryPre kvLookup_check_safe init writable hpre) havoc
  rw [hmap, kvLookup_static_stack_bound] at hres
  exact hres

/-! ### Hardened Demo 2: Concrete `>= 2 KB` `netHdrValidate2kbProg` (ZERO vacuous hypotheses!) -/

def netHdrEntryPre : EntryExtentPre :=
  { readableSlices := [(0, 1, 2 ^ 30 - 1)] }

def netHdrLinkedImageChunks : List (List UInt8) :=
  buildLinkedImageChunks netHdrValidate2kbChunks netHdrLinkedCallees

theorem netHdrValidate2kb_validate_linked :
    validateLinkedBinary netHdrValidate2kbProg netHdrLinkedCallees netHdrValidate2kbChunks netHdrLinkedImageChunks = true := rfl

theorem netHdrValidate2kb_check_safe :
    checkProgSafe netHdrValidate2kbProg (netHdrLinkedCallees.map LinkedCallee.toLinkEntry) netHdrEntryPre = true := rfl

/-- **Hardened Demo 2 Concrete Linked-Binary Theorem**:
Universally quantified over ALL arbitrary `stackMem0 : Mem` and adversarial `havoc : Nat → CallerSavedHavoc`!
Certifies the entire `>= 2 KB` Ethernet/IPv4/TCP validator down to concrete linked image bytes
(`validateLinkedBinary` + `checkProgSafe` by `rfl`, ZERO vacuous hypotheses!). -/
theorem netHdrValidate2kb_concrete_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 400 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat netHdrEntryPre init writable) :
    let spec := evalScalarCallProg netHdrValidate2kbProg netHdrValidate2kbLinks
      init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary netHdrLinkedImageChunks.flatten netHdrLinkedCallees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ stepBound netHdrValidate2kbProg netHdrValidate2kbLinks init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 400 := by
  dsimp only
  intro havoc
  have hmap : netHdrLinkedCallees.map LinkedCallee.toLinkEntry = netHdrValidate2kbLinks := rfl
  have hfr : ∀ lc ∈ netHdrLinkedCallees, CalleeFramePreserving lc.contract := by
    intro lc hlc
    simp only [netHdrLinkedCallees, List.mem_cons, List.not_mem_nil, or_false] at hlc
    subst hlc; exact rfc1071_frame_preserving _
  have hst : staticStackBound netHdrValidate2kbProg (netHdrLinkedCallees.map LinkedCallee.toLinkEntry) ≤ stackLimit := by
    rw [hmap, netHdrValidate2kb_static_stack_bound]; exact hstack
  have hres := validateLinkedBinary_sound netHdrValidate2kbProg netHdrLinkedCallees
    netHdrValidate2kbChunks netHdrLinkedImageChunks
    netHdrValidate2kb_validate_linked hfr init writable stackLimit stackMem0 halign hst hdisj
    (checkProgSafe_sound netHdrValidate2kbProg _ netHdrEntryPre netHdrValidate2kb_check_safe init writable hpre) havoc
  rw [hmap, netHdrValidate2kb_static_stack_bound] at hres
  exact hres

/-! ### Hardened Demo 3: Concrete `scale512b`, `scale2kb`, `scale4kb` Linked Binaries -/

def scaleEntryPre : EntryExtentPre :=
  { readableSlices := [(0, 1, 2 ^ 30 - 1)] }

def mkScaleLinkedCalleesAt (o0 o1 : Nat) : List LinkedCallee :=
  [ { targetOff := o0,
      contract := fnv1aHashU8Contract fnv1aHashU8DefaultHash,
      calleeBytes := X86_64Fnv1aSem.fnv1aHashU8Bytes,
      execFn := execFnv1aCallee,
      peakStackFn := execFnv1aPeakStack,
      sound := fnv1a_hash_u8_callee_sound fnv1aHashU8DefaultHash },
    { targetOff := o1,
      contract := rfc1071CksumU8Contract rfc1071CksumU8DefaultHash,
      calleeBytes := X86_64CksumSem.rfc1071CksumBytes,
      execFn := execCksumCallee,
      peakStackFn := execCksumPeakStack,
      sound := rfc1071_cksum_u8_callee_sound rfc1071CksumU8DefaultHash } ]

def scale512bLinkedCallees : List LinkedCallee := mkScaleLinkedCalleesAt 608 656
def scale2kbLinkedCallees  : List LinkedCallee := mkScaleLinkedCalleesAt 2112 2160
def scale4kbLinkedCallees  : List LinkedCallee := mkScaleLinkedCalleesAt 4144 4192

/-- Top-level linked-callee chunk tail emitter (no `let rec` closure overhead!). -/
def emitLinkedCalleesTail (pos : Nat) : List LinkedCallee → List (List UInt8)
  | [] => []
  | lc :: rest =>
    let pad := if pos ≤ lc.targetOff then List.replicate (lc.targetOff - pos) 0xCC else []
    pad :: lc.calleeBytes :: emitLinkedCalleesTail (lc.targetOff + fastListLen lc.calleeBytes) rest

/-- Accumulator-based linked image chunk emitter (`O(log N)` depth, ZERO `callerChunks ++ ...`!). -/
def emitLinkedProgChunksAt (prog : ScalarCallProg) (callerLen : Nat) (callees : List LinkedCallee) :
    List (List UInt8) :=
  let linkTable := callees.map LinkedCallee.toLinkEntry
  prologueBytes prog.frameBytes ::
    emitStmtChunksAcc linkTable prog.body 40
      (epilogueBytes prog.retSlot prog.frameBytes :: emitLinkedCalleesTail callerLen callees)

def scale512bLinkedImageChunks : List (List UInt8) := emitLinkedProgChunksAt scale512bProg 603 scale512bLinkedCallees
def scale2kbLinkedImageChunks  : List (List UInt8) := emitLinkedProgChunksAt scale2kbProg 2099 scale2kbLinkedCallees
def scale4kbLinkedImageChunks  : List (List UInt8) := emitLinkedProgChunksAt scale4kbProg 4139 scale4kbLinkedCallees

theorem scale512b_validate_linked :
    validateLinkedBinary scale512bProg scale512bLinkedCallees scale512bChunks scale512bLinkedImageChunks = true := rfl
theorem scale2kb_validate_linked :
    validateLinkedBinary scale2kbProg scale2kbLinkedCallees scale2kbChunks scale2kbLinkedImageChunks = true := rfl
theorem scale4kb_validate_linked :
    validateLinkedBinary scale4kbProg scale4kbLinkedCallees scale4kbChunks scale4kbLinkedImageChunks = true := rfl

theorem scale512b_check_safe :
    checkProgSafe scale512bProg (scale512bLinkedCallees.map LinkedCallee.toLinkEntry) scaleEntryPre = true := rfl
theorem scale2kb_check_safe :
    checkProgSafe scale2kbProg (scale2kbLinkedCallees.map LinkedCallee.toLinkEntry) scaleEntryPre = true := rfl
theorem scale4kb_check_safe :
    checkProgSafe scale4kbProg (scale4kbLinkedCallees.map LinkedCallee.toLinkEntry) scaleEntryPre = true := rfl

private theorem scale_frames_at (o0 o1 : Nat) :
    ∀ lc ∈ mkScaleLinkedCalleesAt o0 o1, CalleeFramePreserving lc.contract := by
  intro lc hlc
  simp only [mkScaleLinkedCalleesAt, List.mem_cons, List.not_mem_nil, or_false] at hlc
  rcases hlc with rfl | rfl
  · exact fnv1a_frame_preserving _
  · exact rfc1071_frame_preserving _

theorem scale512b_concrete_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8) (hstack : 96 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat scaleEntryPre init writable) :
    let linkTable := scale512bLinkedCallees.map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg scale512bProg linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary scale512bLinkedImageChunks.flatten scale512bLinkedCallees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ stepBound scale512bProg linkTable init ∧
      post.halted = true ∧ post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 96 :=
  validateLinkedBinary_sound scale512bProg scale512bLinkedCallees scale512bChunks scale512bLinkedImageChunks
    scale512b_validate_linked (scale_frames_at 608 656) init writable stackLimit stackMem0 halign hstack hdisj
    (checkProgSafe_sound scale512bProg _ scaleEntryPre scale512b_check_safe init writable hpre)

theorem scale2kb_concrete_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8) (hstack : 96 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat scaleEntryPre init writable) :
    let linkTable := scale2kbLinkedCallees.map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg scale2kbProg linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary scale2kbLinkedImageChunks.flatten scale2kbLinkedCallees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ stepBound scale2kbProg linkTable init ∧
      post.halted = true ∧ post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 96 :=
  validateLinkedBinary_sound scale2kbProg scale2kbLinkedCallees scale2kbChunks scale2kbLinkedImageChunks
    scale2kb_validate_linked (scale_frames_at 2112 2160) init writable stackLimit stackMem0 halign hstack hdisj
    (checkProgSafe_sound scale2kbProg _ scaleEntryPre scale2kb_check_safe init writable hpre)

theorem scale4kb_concrete_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8) (hstack : 96 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat scaleEntryPre init writable) :
    let linkTable := scale4kbLinkedCallees.map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg scale4kbProg linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary scale4kbLinkedImageChunks.flatten scale4kbLinkedCallees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ stepBound scale4kbProg linkTable init ∧
      post.halted = true ∧ post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 96 :=
  validateLinkedBinary_sound scale4kbProg scale4kbLinkedCallees scale4kbChunks scale4kbLinkedImageChunks
    scale4kb_validate_linked (scale_frames_at 4144 4192) init writable stackLimit stackMem0 halign hstack hdisj
    (checkProgSafe_sound scale4kbProg _ scaleEntryPre scale4kb_check_safe init writable hpre)

/-! ### Hardened Demo 4: True Multi-Level Compositional Closure (`D → A → B → C`, Depth-2 & Depth-3!) -/

def layer1Hash : String := "nssa15_layer1_mix_hash_v1"
def layer2Hash : String := "nssa15_layer2_double_mix_v1"

/-- Level 1 (`B → C`): calls leaf `fnv1a_hash_u8` and mixes with golden-ratio constant. -/
def layer1Prog : ScalarCallProg :=
  { numSlots := 6,
    frameBytes := 48,
    retSlot := 4,
    body := seqStmts [
      .setConst 5 0x9e3779b97f4a7c15#64,
      .call 4 0 fnv1aHashU8DefaultHash [0, 1],
      .binOp .bxor 4 4 5
    ] }

def layer1EntryPre : EntryExtentPre := { readableSlices := [(0, 1, 2 ^ 30 - 1)] }
def layer1FnvOff : Nat := align16 (progByteLen layer1Prog)

def layer1Callees : List LinkedCallee :=
  [ { targetOff := layer1FnvOff,
      contract := fnv1aHashU8Contract fnv1aHashU8DefaultHash,
      calleeBytes := X86_64Fnv1aSem.fnv1aHashU8Bytes,
      execFn := execFnv1aCallee,
      peakStackFn := execFnv1aPeakStack,
      sound := fnv1a_hash_u8_callee_sound fnv1aHashU8DefaultHash } ]

def layer1Chunks : List (List UInt8) :=
  emitProgChunks layer1Prog (layer1Callees.map LinkedCallee.toLinkEntry)

def layer1LinkedImageChunks : List (List UInt8) :=
  buildLinkedImageChunks layer1Chunks layer1Callees

private theorem layer1_frames : ∀ lc ∈ layer1Callees, CalleeFramePreserving lc.contract := by
  intro lc hlc; simp only [layer1Callees, List.mem_cons, List.not_mem_nil, or_false] at hlc
  subst hlc; exact fnv1a_frame_preserving _

private theorem layer1_res :
    ∀ lc ∈ layer1Callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by
  intro lc hlc; simp only [layer1Callees, List.mem_cons, List.not_mem_nil, or_false] at hlc
  subst hlc; exact fnv1a_hash_u8_resource_sound _

/-- Lift Level-1 caller `B` (`B → C`) into a first-class `LinkedCallee` via
`caller_to_callee_inclusive_contract` (genuinely threading `fnv1a` leaf fuel!). -/
noncomputable def layer1AsCallee (off : Nat) : LinkedCallee :=
  caller_to_callee_inclusive_contract layer1Hash 2 off layer1Prog layer1Callees
    layer1Chunks layer1LinkedImageChunks layer1EntryPre rfl rfl rfl layer1_frames layer1_res

theorem layer1_callee_stack_bound (off : Nat) :
    (layer1AsCallee off).contract.calleeStackBytes = 64 := rfl

/-- Level 2 (`A → B → C`): calls `layer1AsCallee` SOLELY via its exported `CalleeContract`! -/
def layer2Prog : ScalarCallProg :=
  { numSlots := 6,
    frameBytes := 48,
    retSlot := 4,
    body := seqStmts [
      .call 4 0 layer1Hash [0, 1],
      .binOp .add 4 4 1
    ] }

def layer2EntryPre : EntryExtentPre := { readableSlices := [(0, 1, 2 ^ 30 - 1)] }
def layer2CalleeOff : Nat := align16 (progByteLen layer2Prog)

noncomputable def layer2Callees : List LinkedCallee := [layer1AsCallee layer2CalleeOff]

noncomputable def layer2Chunks : List (List UInt8) :=
  emitProgChunks layer2Prog (layer2Callees.map LinkedCallee.toLinkEntry)

noncomputable def layer2LinkedImageChunks : List (List UInt8) :=
  buildLinkedImageChunks layer2Chunks layer2Callees

private theorem layer2_frames : ∀ lc ∈ layer2Callees, CalleeFramePreserving lc.contract := by
  intro lc hlc; simp only [layer2Callees, List.mem_cons, List.not_mem_nil, or_false] at hlc
  subst hlc
  exact callerToCalleeContract_frame_preserving layer1Hash 2 layer1Prog layer1Callees layer1EntryPre rfl rfl layer1_frames

theorem layer2_depth2_stack_bound :
    staticStackBound layer2Prog (layer2Callees.map LinkedCallee.toLinkEntry) = 128 := rfl

/-- **Depth-2 Multi-Level Compositional Closure Theorem (`A → B → C`)**:
Universally quantified over ALL adversarial `havoc : Nat → CallerSavedHavoc`!
Certifies `layer2Prog` calling `layer1AsCallee` solely from `layer1`'s exported `CalleeContract`
(ZERO unfolding of `B` or `C`!), with exact static stack bound `128 B` and `stepBound`! -/
theorem layer2_depth2_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 128 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat layer2EntryPre init writable) :
    let linkTable := layer2Callees.map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg layer2Prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary layer2LinkedImageChunks.flatten layer2Callees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ stepBound layer2Prog linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 128 :=
  validateLinkedBinary_sound layer2Prog layer2Callees layer2Chunks layer2LinkedImageChunks
    rfl layer2_frames init writable stackLimit stackMem0 halign hstack hdisj
    (checkProgSafe_sound layer2Prog _ layer2EntryPre rfl init writable hpre)

private theorem layer2_res :
    ∀ lc ∈ layer2Callees, CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by
  intro lc hlc
  simp only [layer2Callees, List.mem_cons, List.not_mem_nil, or_false] at hlc
  subst hlc
  exact caller_to_callee_inclusive_contract_resource_sound layer1Hash 2 layer2CalleeOff layer1Prog layer1Callees
    layer1Chunks layer1LinkedImageChunks layer1EntryPre rfl rfl rfl layer1_frames layer1_res

/-- **Depth-2 Inclusive Resource-Bounded Theorem (`layer2_depth2_inclusive_certified`)**:
Proves `ExecLinkedBinaryResource` across a multi-level lifted callee (`A → B → C`), discharging
BOTH `layer1AsCallee`'s real peak stack (`≤ 64 B`, via non-vacuous `lc.peakStackFn`) AND truly
inclusive nested step budget (summing `A` + `B` + leaf `C`!), universally over ALL `stackMem0 : Mem`
and `havoc : Nat → CallerSavedHavoc`! -/
theorem layer2_depth2_inclusive_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 128 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat layer2EntryPre init writable) :
    let linkTable := layer2Callees.map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg layer2Prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecLinkedBinaryResource layer2LinkedImageChunks.flatten layer2Callees havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ callerStepBound layer2Prog linkTable init ∧
      totalSteps ≤ inclusiveStepBound layer2Prog layer2Callees init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 128 :=
  validateLinkedBinary_inclusive_sound layer2Prog layer2Callees layer2Chunks layer2LinkedImageChunks
    rfl layer2_frames layer2_res init writable stackLimit stackMem0 halign hstack hdisj
    (checkProgSafe_sound layer2Prog _ layer2EntryPre rfl init writable hpre)

/-- Lift Level-2 caller `A` (`A → B → C`) into a first-class `LinkedCallee` via
`caller_to_callee_inclusive_contract` (genuinely threading `A` + `B` + leaf `C` fuel!). -/
noncomputable def layer2AsCallee (off : Nat) : LinkedCallee :=
  caller_to_callee_inclusive_contract layer2Hash 2 off layer2Prog layer2Callees
    layer2Chunks layer2LinkedImageChunks layer2EntryPre rfl rfl rfl layer2_frames layer2_res

/-- Level 3 (`D → A → B → C`): calls `layer2AsCallee` SOLELY via its exported `CalleeContract`! -/
def layer3Prog : ScalarCallProg :=
  { numSlots := 6,
    frameBytes := 48,
    retSlot := 4,
    body := seqStmts [
      .call 4 0 layer2Hash [0, 1],
      .binOp .bxor 4 4 2
    ] }

def layer3EntryPre : EntryExtentPre := { readableSlices := [(0, 1, 2 ^ 30 - 1)] }
def layer3CalleeOff : Nat := align16 (progByteLen layer3Prog)

noncomputable def layer3Callees : List LinkedCallee := [layer2AsCallee layer3CalleeOff]

noncomputable def layer3Chunks : List (List UInt8) :=
  emitProgChunks layer3Prog (layer3Callees.map LinkedCallee.toLinkEntry)

noncomputable def layer3LinkedImageChunks : List (List UInt8) :=
  buildLinkedImageChunks layer3Chunks layer3Callees

private theorem layer3_frames : ∀ lc ∈ layer3Callees, CalleeFramePreserving lc.contract := by
  intro lc hlc; simp only [layer3Callees, List.mem_cons, List.not_mem_nil, or_false] at hlc
  subst hlc
  exact callerToCalleeContract_frame_preserving layer2Hash 2 layer2Prog layer2Callees layer2EntryPre rfl rfl layer2_frames

theorem layer3_depth3_stack_bound :
    staticStackBound layer3Prog (layer3Callees.map LinkedCallee.toLinkEntry) = 192 := rfl

/-- **Depth-3 Multi-Level Compositional Closure Theorem (`D → A → B → C`)**:
Universally quantified over ALL arbitrary `stackMem0 : Mem` and adversarial `havoc : Nat → CallerSavedHavoc`!
Certifies `layer3Prog` calling `layer2AsCallee` solely from `layer2`'s exported `CalleeContract`
(ZERO unfolding of `A`, `B`, or `C`!), with exact static stack bound `192 B` and `stepBound`! -/
theorem layer3_depth3_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat layer3EntryPre init writable) :
    let linkTable := layer3Callees.map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg layer3Prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecLinkedBinary layer3LinkedImageChunks.flatten layer3Callees havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ stepBound layer3Prog linkTable init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 192 :=
  validateLinkedBinary_sound layer3Prog layer3Callees layer3Chunks layer3LinkedImageChunks
    rfl layer3_frames init writable stackLimit stackMem0 halign hstack hdisj
    (checkProgSafe_sound layer3Prog _ layer3EntryPre rfl init writable hpre)

/-- **Depth-3 Inclusive Resource-Bounded Theorem (`layer3_depth3_inclusive_certified`)**:
Proves `ExecLinkedBinaryResource` across a Depth-3 compositional chain (`D → A → B → C`),
discharging `layer2AsCallee`'s non-vacuous `CalleeResourceSound` via
`caller_to_callee_inclusive_contract_resource_sound` (strictly summing `D` + `A` + `B` + leaf `C`
fuel and verifying real `lc.peakStackFn`!) without unfolding `A`, `B`, or `C`, universally over ALL
`stackMem0 : Mem` and `havoc : Nat → CallerSavedHavoc`! -/
theorem layer3_depth3_inclusive_certified
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 192 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : EntryPreSat layer3EntryPre init writable) :
    let linkTable := layer3Callees.map LinkedCallee.toLinkEntry
    let spec := evalScalarCallProg layer3Prog linkTable init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps totalSteps : Nat) (post : CallLinkState),
      ExecLinkedBinaryResource layer3LinkedImageChunks.flatten layer3Callees havoc steps totalSteps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ callerStepBound layer3Prog linkTable init ∧
      totalSteps ≤ inclusiveStepBound layer3Prog layer3Callees init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 192 := by
  have hresSound : ∀ lc ∈ layer3Callees,
      CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract := by
    intro lc hlc
    simp only [layer3Callees, List.mem_cons, List.not_mem_nil, or_false] at hlc
    subst hlc
    exact caller_to_callee_inclusive_contract_resource_sound layer2Hash 2 layer3CalleeOff layer2Prog
      layer2Callees layer2Chunks layer2LinkedImageChunks layer2EntryPre rfl rfl rfl layer2_frames layer2_res
  exact validateLinkedBinary_inclusive_sound layer3Prog layer3Callees layer3Chunks layer3LinkedImageChunks
    rfl layer3_frames hresSound init writable stackLimit stackMem0 halign hstack hdisj
    (checkProgSafe_sound layer3Prog _ layer3EntryPre rfl init writable hpre)

/-! ### Hardened Fail-Closed Negative Controls (NSSA-1.5 — All Machine-Proved by `rfl`!) -/

/-- Negative Control 9: 1-bit tamper inside a linked callee's `.text` bytes -> rejected by `validateLinkedBinary`! -/
theorem neg_tampered_linked_callee_byte :
    validateLinkedBinary kvLookupProg kvLookupLinkedCallees kvLookupChunks
      (tamperChunkBit kvLookupLinkedImageChunks (kvLookupChunks.length + 1) 0) = false := rfl

/-- Negative Control 10: non-padding byte (`0x00`) in alignment gap -> rejected by `validateLinkedBinary`! -/
theorem neg_tampered_linked_pad_byte :
    validateLinkedBinary kvLookupProg kvLookupLinkedCallees kvLookupChunks
      (tamperChunkBit kvLookupLinkedImageChunks kvLookupChunks.length 0) = false := rfl

/-- Negative Control 11: out-of-bounds `load` (unbounded offset) -> rejected by `checkProgSafe`! -/
def oobLoadProg : ScalarCallProg :=
  { numSlots := 6, frameBytes := 48, retSlot := 4,
    body := seqStmts [.setConst 5 64#64, .load .u64 4 0 5] }

theorem neg_oob_load_rejected :
    checkProgSafe oobLoadProg [] { readableConst := [(0, 32)] } = false := rfl

/-- Negative Control 12: calling `fnv1a_hash_u8` on an unvalidated buffer slice -> rejected by `checkProgSafe`! -/
def uncheckedSliceCallProg : ScalarCallProg :=
  { numSlots := 6, frameBytes := 48, retSlot := 4,
    body := .call 4 0 fnv1aHashU8DefaultHash [0, 1] }

theorem neg_unchecked_callee_slice_rejected :
    checkProgSafe uncheckedSliceCallProg kvLookupLinks {} = false := rfl

/-- Negative Control 13: `forLoop` with unbounded count slot -> rejected by `checkProgSafe`! -/
def unboundedLoopProg : ScalarCallProg :=
  { numSlots := 6, frameBytes := 48, retSlot := 0,
    body := .forLoop 1 4 .nop }

theorem neg_unbounded_for_loop_rejected :
    checkProgSafe unboundedLoopProg [] {} = false := rfl

/-- Negative Control 14 (`neg_linked_swapped_callee_byte`):
Flipping 1 bit inside a mapped callee inside `linkedImageChunks` is REJECTED by `validateLinkedBinary`
even while `validateScalarCallProg` on the untampered `callerChunks` still returns `true`! -/
theorem neg_linked_swapped_callee_byte :
    validateScalarCallProg kvLookupProg (kvLookupLinkedCallees.map LinkedCallee.toLinkEntry) kvLookupChunks = true ∧
    validateLinkedBinary kvLookupProg kvLookupLinkedCallees kvLookupChunks
      (tamperChunkBit kvLookupLinkedImageChunks (kvLookupChunks.length + 1) 0) = false :=
  ⟨rfl, rfl⟩

/-- Negative Control 15 (`neg_linked_forged_entry_offset`):
Shifting a callee's `targetOff` in the link table -> rejected fail-closed by `validateLinkedBinary`! -/
def kvLookupForgedOffsetCallees : List LinkedCallee :=
  [ { targetOff := kvLookupFnvOff + 16,
      contract := fnv1aHashU8Contract fnv1aHashU8DefaultHash,
      calleeBytes := X86_64Fnv1aSem.fnv1aHashU8Bytes,
      execFn := execFnv1aCallee,
      peakStackFn := execFnv1aPeakStack,
      sound := fnv1a_hash_u8_callee_sound fnv1aHashU8DefaultHash },
    { targetOff := kvLookupMemEqOff + 16,
      contract := bytesEqAvx512Contract bytesEqAvx512DefaultHash,
      calleeBytes := X86_64MemEqSem.bytesEqAvx512Bytes,
      execFn := execBytesEqCallee,
      peakStackFn := execBytesEqPeakStack,
      sound := bytes_eq_avx512_callee_sound bytesEqAvx512DefaultHash } ]

theorem neg_linked_forged_entry_offset :
    validateLinkedBinary kvLookupProg kvLookupForgedOffsetCallees kvLookupChunks kvLookupLinkedImageChunks = false := rfl

/-- Negative Control 16 (`neg_one_byte_past_extent_rejected`):
Reading 1 byte past `EntryExtentPre` (`offset 32` of a 32-byte `readableConst` buffer) is REJECTED
by `checkProgSafe` (while offset `31` of the same buffer is ACCEPTED)! -/
def oneBytePastExtentProg : ScalarCallProg :=
  { numSlots := 6, frameBytes := 48, retSlot := 4,
    body := seqStmts [.setConst 5 32#64, .load .u8 4 0 5] }

def lastByteInExtentProg : ScalarCallProg :=
  { numSlots := 6, frameBytes := 48, retSlot := 4,
    body := seqStmts [.setConst 5 31#64, .load .u8 4 0 5] }

theorem neg_one_byte_past_extent_rejected :
    checkProgSafe lastByteInExtentProg [] { readableConst := [(0, 32)] } = true ∧
    checkProgSafe oneBytePastExtentProg [] { readableConst := [(0, 32)] } = false :=
  ⟨rfl, rfl⟩

/-! ### Non-Vacuity Witnesses (`kvLookup_entryPre_inhabited` & `netHdrValidate2kb_entryPre_inhabited`) -/

private theorem readU64_zero_mem (addr : BitVec 64) : readU64 (fun _ => 0) addr = 0#64 := by
  simp [readU64]

/-- Non-Vacuity Witness 1: concrete aligned, stack-disjoint machine state satisfying
ALL preconditions of `kvLookup_concrete_certified`! -/
theorem kvLookup_entryPre_inhabited :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 224 init.readable writable ∧
      EntryPreSat kvLookupEntryPre init writable := by
  let init : MemAbiInitState :=
    { rdi := 0x10000#64, rsi := 16#64, rdx := 0x20000#64, rcx := 3#64,
      rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
      rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
      rsp0 := 0x700008#64, retAddr := 0x400000#64,
      zf0 := none, sf0 := none, of0 := none, cf0 := none,
      mem0 := fun _ => 0, readable := [(0x10000#64, 16#64), (0x20000#64, 128#64)] }
  refine ⟨init, [], by decide, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_, (fun _ h => by cases h)⟩
    intro r hr
    simp only [init, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), ?_, ?_, (fun _ h => by cases h)⟩
    · intro s hs
      simp only [kvLookupEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hs
      subst hs
      exact ⟨by decide, by decide, ⟨by decide, Or.inr (by decide)⟩⟩
    · intro t ht
      simp only [kvLookupEntryPre, List.mem_cons, List.not_mem_nil, or_false] at ht
      subst ht
      refine ⟨by decide, by decide, by decide, ⟨by decide, Or.inr (by decide)⟩, ?_⟩
      intro idx _ _
      simp only [init, readU64_zero_mem, spanInRanges]
      exact fun _ => ⟨by decide, Or.inl trivial⟩

/-- Non-Vacuity Witness 2: concrete aligned, stack-disjoint machine state satisfying
ALL preconditions of `netHdrValidate2kb_concrete_certified`! -/
theorem netHdrValidate2kb_entryPre_inhabited :
    ∃ (init : MemAbiInitState) (writable : List MemRange),
      init.rsp0.toNat % 16 = 8 ∧
      StackMemDisjoint init.rsp0 400 init.readable writable ∧
      EntryPreSat netHdrEntryPre init writable := by
  let init : MemAbiInitState :=
    { rdi := 0x10000#64, rsi := 64#64, rdx := 443#64, rcx := 0x10#64,
      rax0 := 0#64, r8_0 := 0#64, r9_0 := 0#64, r10_0 := 0#64, r11_0 := 0#64,
      rbx0 := 0#64, rbp0 := 0#64, r12_0 := 0#64, r13_0 := 0#64, r14_0 := 0#64, r15_0 := 0#64,
      rsp0 := 0x700008#64, retAddr := 0x400000#64,
      zf0 := none, sf0 := none, of0 := none, cf0 := none,
      mem0 := fun _ => 0, readable := [(0x10000#64, 64#64)] }
  refine ⟨init, [], by decide, ?_, ?_⟩
  · refine ⟨by decide, by decide, by decide, ?_, (fun _ h => by cases h)⟩
    intro r hr
    simp only [init, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr; exact ⟨by decide, by decide⟩
  · refine ⟨(fun _ h => by cases h), (fun _ h => by cases h), ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    intro s hs
    simp only [netHdrEntryPre, List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    exact ⟨by decide, by decide, ⟨by decide, Or.inr (by decide)⟩⟩

/-- Reflective non-vacuity checks via `checkEntryExtentPreSat` (discharged by `rfl`!). -/
theorem kvLookup_entryPre_nonvacuous : checkEntryExtentPreSat kvLookupEntryPre = true := rfl
theorem netHdr_entryPre_nonvacuous : checkEntryExtentPreSat netHdrEntryPre = true := rfl
theorem layer3_entryPre_nonvacuous : checkEntryExtentPreSat layer3EntryPre = true := rfl

/-- Negative Control 17 (`neg_unsat_entryExtentPre_rejected`):
An unsatisfiable `EntryExtentPre` requesting `size >= 2^62` is REJECTED fail-closed (`false := rfl`)! -/
theorem neg_unsat_entryExtentPre_rejected :
    checkEntryExtentPreSat { readableConst := [(0, 2 ^ 62)] } = false := rfl

/-- Negative Control 18 (`neg_unsat_entryExtentPre_bounds_rejected`):
An unsatisfiable `EntryExtentPre` with contradictory `argBounds` (`lo = 10, hi = 5`) is REJECTED! -/
theorem neg_unsat_entryExtentPre_bounds_rejected :
    checkEntryExtentPreSat { argBounds := [(0, 10, 5)] } = false := rfl

/-- Negative Control 19 (`neg_fable_uninit_if_leak_rejected`, closes `P0-1`):
Fable's `fn leak(%a..%d) { if %a { %x = const 7 }; ret %x }` writes slot 4 ONLY on the `then` branch
and returns slot 4 — REJECTED fail-closed by `checkProgSafe` (`= false := rfl`)! -/
def fableUninitIfLeakProg : ScalarCallProg :=
  { numSlots := 6, frameBytes := 48, retSlot := 4,
    body := .ifNz 0 (.setConst 4 7#64) .nop }

theorem neg_fable_uninit_if_leak_rejected :
    checkProgSafe fableUninitIfLeakProg [] {} = false := rfl

/-- Negative Control 20 (`neg_zero_trip_loop_uninit_read_rejected`, closes `P0-1`):
A 0-trip-loop local write `for %i < %a { %x = const 7 }; ret %x` is NOT definitely initialized
after the loop — REJECTED fail-closed by `checkProgSafe` (`= false := rfl`)! -/
def zeroTripLoopUninitReadProg : ScalarCallProg :=
  { numSlots := 6, frameBytes := 48, retSlot := 4,
    body := .forLoop 0 5 (.setConst 4 7#64) }

theorem neg_zero_trip_loop_uninit_read_rejected :
    checkProgSafe zeroTripLoopUninitReadProg [] { argBounds := [(0, 0, 16)] } = false := rfl

end HardenedDemos

end X86_64CallLinkSem
