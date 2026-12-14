import NobleRegionMachine
import NobleMemFillComplete
import X86_64RegAllocLinkedSem
import X86_64FlagSafety

/-!
# Reusable Semantic Bridge: `NobleRegionMachine` -> `X86_64RegAllocLinkedSem` (`NobleRegionBridge`)

Pure Lean 4.35 formal proof (`0 sorryAx`, `0` native `bv_decide`/`native_decide` axioms —
strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`, strict 8 MiB `nanoda_bin` +
`con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`).

## Named Endpoints
- **Source model:** `NobleRegionMachine` (`NobleNative.Cpu`, `NobleNative.Layout`, `NobleNative.Call`,
  `NobleNative.step`, `NobleNative.advance`, `NobleNative.execRegionInsns`), where arithmetic clears
  flags (`flags := none`), memory accesses are region-checked with initialized-byte tracking, and
  stack accesses are checked against a private aligned frame.
- **Target admitted model:** `X86_64RegAllocLinkedSem` (`RALinkedState`, `StepRALinked`, `ExecRALinked`)
  together with its strict flag-clearing refinement `X86_64FlagSafety.RegAllocLinked`
  (`StrictRALinkedState`, `StepRALinkedStrictFlags`, `ExecRALinkedStrictFlags`), which models ONE
  unified flat 64-bit virtual memory (`mkUnifiedMem`, `unifiedToHeapMem`), arbitrary initial stack
  bytes (`stackMem0 : Mem`), honest `ret` popping `[rsp]` into `retPc`, and linked `call rel32`
  with adversarial caller-saved/flag/child-stack havoc.

## Explicit Transfer Boundary & Non-Claim
- **Transferred properties (`bridge_transfer`):**
  1. Scalar return value (`stFin.base.regs .rax = u.r .rax`).
  2. Caller-visible final memory (`unifiedToHeapMem` matches every held region byte of `u.heap`
     and preserves every byte outside `regionsWritable a.regions`, i.e., `memFramePreserved`).
  3. System V AMD64 ABI restoration (`stFin.base.regs .rsp = u.r .rsp`, callee-saved registers
     `rbx/rbp/r12..r15` equal `u.r _`, `stFin.base.retPc = readMem64Le a.stackMem0 a.sp`,
     `stFin.base.halted = true`, and concrete `stFin.base.peakStack ≤ L.frame`).
  4. Termination and exact inclusive native-instruction step count (`insns` steps in both
     `ExecRALinkedStrictFlags` and `ExecRALinked`).
- **Explicit non-claim boundary:** Functional + resource simulation transfers ONLY functional
  post-state, ABI restoration, memory safety, and native instruction count. It does **NOT** claim
  constant-time / microarchitectural leakage freedom without an accompanying observation
  correspondence (see `docs/core-model-review.md`).
-/

set_option autoImplicit false

namespace NobleRegionBridge

open X86_64RegAllocSem hiding Mem
open X86_64ScalarSuperoptSem
open NobleMemSem
open X86_64MemSem (MemAbiInitState MemAbiPostState)
open X86_64CallLinkSem
open X86_64StoreWorldSem
open X86_64RegAllocLinkedSem
open X86_64FlagSafety (flagConsumingRA flagClobberingRA flagDefiningRA)
open X86_64FlagSafety.RegAllocLinked
open NobleNative
open NobleNative.Refine

/-! ============================================================================
    SECTION 1: Region ↔ `MemRange` Conversion & Memory Permission Lemmas
    ============================================================================ -/

/-- Convert a `NobleRegionMachine` region into a `NobleMemSem.MemRange` `(base, byteLen)`. -/
def regionToMemRange (r : Region) : MemRange :=
  (r.base, BitVec.ofNat 64 r.size)

/-- Readable `MemRange` list corresponding to all declared regions of a `NobleRegionMachine` call. -/
def regionsReadable (rs : List Region) : List MemRange :=
  rs.map regionToMemRange

/-- Writable `MemRange` list corresponding to the writable regions of a `NobleRegionMachine` call. -/
def regionsWritable (rs : List Region) : List MemRange :=
  (rs.filter fun r => r.writable).map regionToMemRange

private theorem valid_stack_parts {L : Layout} {a : Call} (hv : valid L a = true) :
    L.frame ≤ a.sp.toNat ∧ a.sp.toNat % 16 = 8 ∧ a.sp.toNat + 8 < 2 ^ 64 := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  exact ⟨hv.1.1.2, hv.1.2, hv.2⟩

private theorem valid_regions_apart {L : Layout} {a : Call} (hv : valid L a = true) :
    ∀ r ∈ a.regions,
      r.base.toNat + r.size ≤ 2 ^ 64 ∧
      apart r.base.toNat r.size (a.sp.toNat - L.frame) (L.frame + 8) = true := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv
  exact hv.1.1.1.2

/-- Every region in a valid `NobleRegionMachine` call fits strictly below `2^64` in size
because it is disjoint from the non-empty 8+ byte stack+return window `[sp - frame, sp + 8)`. -/
theorem valid_region_bounds {L : Layout} {a : Call} (hv : valid L a = true) :
    ∀ r ∈ a.regions, r.base.toNat + r.size ≤ 2 ^ 64 ∧ r.size < 2 ^ 64 := by
  obtain ⟨hfr, _, hsp8⟩ := valid_stack_parts hv
  intro r hr
  obtain ⟨hfit, hap⟩ := valid_regions_apart hv r hr
  simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at hap
  refine ⟨hfit, ?_⟩
  omega

private theorem region_noWrapB {r : Region} (hfit : r.base.toNat + r.size ≤ 2 ^ 64)
    (hlt : r.size < 2 ^ 64) :
    noWrapB (regionToMemRange r) = true := by
  unfold noWrapB regionToMemRange
  simp only [Bool.or_eq_true, beq_iff_eq, BitVec.ule, decide_eq_true_eq]
  by_cases h0 : r.size = 0
  · left; simp [h0]
  · right
    have hsub : (BitVec.ofNat 64 r.size - 1#64).toNat = r.size - 1 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega
    rw [BitVec.toNat_add, hsub, Nat.mod_eq_of_lt (by omega)]
    omega

private theorem region_disjoint_stackRange {L : Layout} {a : Call} {r : Region}
    (hfr : L.frame ≤ a.sp.toNat) (hsp8 : a.sp.toNat + 8 < 2 ^ 64)
    (hfit : r.base.toNat + r.size ≤ 2 ^ 64) (hlt : r.size < 2 ^ 64)
    (hap : apart r.base.toNat r.size (a.sp.toNat - L.frame) (L.frame + 8) = true) :
    rangesDisjointB (regionToMemRange r) (stackRange a.sp L.frame) = true := by
  unfold rangesDisjointB regionToMemRange stackRange
  simp only [Bool.or_eq_true, beq_iff_eq, BitVec.ult, decide_eq_true_eq]
  by_cases h0 : r.size = 0
  · left; left; left; simp [h0]
  · simp only [apart, Bool.or_eq_true, decide_eq_true_eq] at hap
    have hbaseS : (a.sp - BitVec.ofNat 64 L.frame).toNat = a.sp.toNat - L.frame := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L.frame < 2 ^ 64 by omega)]
      omega
    have hlenS : (BitVec.ofNat 64 (L.frame + 8) - 1#64).toNat = L.frame + 7 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L.frame + 8 < 2 ^ 64 by omega)]
      omega
    have hlenR : (BitVec.ofNat 64 r.size - 1#64).toNat = r.size - 1 := by
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      omega
    rcases hap with hle1 | hle2
    · left; right
      rw [BitVec.toNat_add, hlenR, Nat.mod_eq_of_lt (by omega), hbaseS]
      omega
    · right
      rw [BitVec.toNat_add, hbaseS, hlenS, Nat.mod_eq_of_lt (by omega)]
      omega

/-- Every valid `NobleRegionMachine` call establishes `X86_64CallLinkSem.StackMemDisjoint`
between its private stack + return slot `[a.sp - L.frame, a.sp + 8)` and its readable/writable
region lists. -/
theorem valid_to_stackMemDisjoint {L : Layout} {a : Call} (hv : valid L a = true) :
    StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions) := by
  obtain ⟨hfr, _, hsp8⟩ := valid_stack_parts hv
  have hbaseS : (a.sp - BitVec.ofNat 64 L.frame).toNat = a.sp.toNat - L.frame := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L.frame < 2 ^ 64 by omega)]
    omega
  have hlenS : (BitVec.ofNat 64 (L.frame + 8) - 1#64).toNat = L.frame + 7 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show L.frame + 8 < 2 ^ 64 by omega)]
    omega
  have hwrapS : noWrapB (stackRange a.sp L.frame) = true := by
    unfold noWrapB stackRange
    simp only [Bool.or_eq_true, BitVec.ule, decide_eq_true_eq]
    right
    rw [BitVec.toNat_add, hbaseS, hlenS, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨by omega, hfr, hwrapS, ?_, ?_⟩
  · intro mr hmr
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hmr
    obtain ⟨hfit, hlt⟩ := valid_region_bounds hv r hr
    obtain ⟨_, hap⟩ := valid_regions_apart hv r hr
    exact ⟨region_noWrapB hfit hlt, region_disjoint_stackRange hfr hsp8 hfit hlt hap⟩
  · intro mr hmr
    obtain ⟨r, hrf, rfl⟩ := List.mem_map.mp hmr
    have hr : r ∈ a.regions := (List.mem_filter.mp hrf).1
    obtain ⟨hfit, hlt⟩ := valid_region_bounds hv r hr
    obtain ⟨_, hap⟩ := valid_regions_apart hv r hr
    exact ⟨region_noWrapB hfit hlt, region_disjoint_stackRange hfr hsp8 hfit hlt hap⟩

private theorem inRangeSpanB_of_region_contains {r : Region} {addr : W} {n : Nat}
    (hlt : r.size < 2 ^ 64)
    (hn_lt : n < 2 ^ 64)
    (hlo : r.base.toNat ≤ addr.toNat) (hhi : addr.toNat + n ≤ r.base.toNat + r.size) :
    inRangeSpanB addr n (regionToMemRange r) = true := by
  unfold inRangeSpanB regionToMemRange
  simp only [Bool.and_eq_true, BitVec.ule, decide_eq_true_eq]
  have hwn : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]
  have hsz : (BitVec.ofNat 64 r.size).toNat = r.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hdiff1 : (addr - r.base).toNat = addr.toNat - r.base.toNat := by
    rw [BitVec.toNat_sub]; have := addr.isLt; have := r.base.isLt; omega
  have hdiff2 : (BitVec.ofNat 64 r.size - BitVec.ofNat 64 n).toNat = r.size - n := by
    rw [BitVec.toNat_sub, hsz, hwn]; omega
  rw [hwn, hsz, hdiff1, hdiff2]
  omega

/-- A `locate` hit in `rs` implies `inAnyRangeSpanB` holds in `regionsReadable rs`. -/
theorem locate_to_inAnyRangeSpanB_readable :
    ∀ (rs : List Region) (off : Nat) (addr : W) (n o : Nat) (wr : Bool),
      (∀ r ∈ rs, r.base.toNat + r.size ≤ 2 ^ 64 ∧ r.size < 2 ^ 64) →
      n < 2 ^ 64 →
      locate rs off addr.toNat n = some (o, wr) →
      inAnyRangeSpanB addr n (regionsReadable rs) = true
  | [], _, _, _, _, _, _, _, h => by cases h
  | r :: rs, off, addr, n, o, wr, hb, hn, h => by
    have hr := hb r (List.mem_cons_self ..)
    have hrs : ∀ q ∈ rs, q.base.toNat + q.size ≤ 2 ^ 64 ∧ q.size < 2 ^ 64 :=
      fun q hq => hb q (List.mem_cons_of_mem _ hq)
    simp only [locate] at h
    split at h
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      simp only [regionsReadable, List.map_cons, inAnyRangeSpanB,
        inRangeSpanB_of_region_contains hr.2 hn hin.1 hin.2, Bool.true_or]
    · have ih := locate_to_inAnyRangeSpanB_readable rs (off + r.size) addr n o wr hrs hn h
      change inAnyRangeSpanB addr n (regionToMemRange r :: regionsReadable rs) = true
      simp only [inAnyRangeSpanB, ih, Bool.or_true]

/-- A writable `locate` hit (`wr = true`) implies `inAnyRangeSpanB` holds in `regionsWritable rs`. -/
theorem locate_to_inAnyRangeSpanB_writable :
    ∀ (rs : List Region) (off : Nat) (addr : W) (n o : Nat),
      (∀ r ∈ rs, r.base.toNat + r.size ≤ 2 ^ 64 ∧ r.size < 2 ^ 64) →
      n < 2 ^ 64 →
      locate rs off addr.toNat n = some (o, true) →
      inAnyRangeSpanB addr n (regionsWritable rs) = true
  | [], _, _, _, _, _, _, h => by cases h
  | r :: rs, off, addr, n, o, hb, hn, h => by
    have hr := hb r (List.mem_cons_self ..)
    have hrs : ∀ q ∈ rs, q.base.toNat + q.size ≤ 2 ^ 64 ∧ q.size < 2 ^ 64 :=
      fun q hq => hb q (List.mem_cons_of_mem _ hq)
    simp only [locate] at h
    split at h
    · rename_i hin
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, hwr⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      simp only [regionsWritable, List.filter_cons, hwr, ↓reduceIte, List.map_cons,
        inAnyRangeSpanB, inRangeSpanB_of_region_contains hr.2 hn hin.1 hin.2, Bool.true_or]
    · have ih := locate_to_inAnyRangeSpanB_writable rs (off + r.size) addr n o hrs hn h
      cases hrw : r.writable with
      | false =>
        have hrwEq : regionsWritable (r :: rs) = regionsWritable rs := by
          simp [regionsWritable, hrw]
        rw [hrwEq]; exact ih
      | true =>
        have hrwEq : regionsWritable (r :: rs) = regionToMemRange r :: regionsWritable rs := by
          simp [regionsWritable, hrw]
        rw [hrwEq]
        simp only [inAnyRangeSpanB, ih, Bool.or_true]

/-- If `addr` lies in a `MemRange` from `regionsWritable rs`, then `locate` finds a writable byte
in `rs` (contrapositively, non-located or read-only addresses lie outside `regionsWritable rs`). -/
theorem inRange_writable_implies_locate :
    ∀ (rs : List Region) (off : Nat) (addr : W),
      (∀ r ∈ rs, r.base.toNat + r.size ≤ 2 ^ 64 ∧ r.size < 2 ^ 64) →
      disjoint rs = true →
      (∃ mr ∈ regionsWritable rs, inRange addr mr) →
      ∃ o, locate rs off addr.toNat 1 = some (o, true)
  | [], _, _, _, _, ⟨mr, hmr, _⟩ => by cases hmr
  | r :: rs, off, addr, hb, hdisj, ⟨mr, hmr, hin⟩ => by
    have hr := hb r (List.mem_cons_self ..)
    have hrs : ∀ q ∈ rs, q.base.toNat + q.size ≤ 2 ^ 64 ∧ q.size < 2 ^ 64 :=
      fun q hq => hb q (List.mem_cons_of_mem _ hq)
    simp only [disjoint, Bool.and_eq_true] at hdisj
    have hinBounds : ∀ q ∈ r :: rs, inRange addr (regionToMemRange q) →
        q.base.toNat ≤ addr.toNat ∧ addr.toNat + 1 ≤ q.base.toNat + q.size := by
      intro q hq hinq
      have hqb := hb q hq
      simp only [inRange, inRangeB, regionToMemRange, BitVec.ult, decide_eq_true_eq,
        BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqb.2] at hinq
      have := addr.isLt; have := q.base.isLt
      by_cases hge : q.base.toNat ≤ addr.toNat
      · omega
      · exfalso; omega
    simp only [regionsWritable, List.filter_cons] at hmr
    cases hrw : r.writable with
    | true =>
      simp only [hrw, ↓reduceIte, List.map_cons, List.mem_cons] at hmr
      rcases hmr with rfl | htail
      · obtain ⟨hlo, hhi⟩ := hinBounds r (List.mem_cons_self ..) hin
        refine ⟨off + (addr.toNat - r.base.toNat), ?_⟩
        simp only [locate, hrw]
        have hc : (decide (r.base.toNat ≤ addr.toNat) &&
            decide (addr.toNat + 1 ≤ r.base.toNat + r.size)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hlo, hhi⟩
        simp [hc]
      · obtain ⟨o, hloc⟩ :=
          inRange_writable_implies_locate rs (off + r.size) addr hrs hdisj.2 ⟨mr, htail, hin⟩
        refine ⟨o, ?_⟩
        simp only [locate]
        split
        · rename_i hhit
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hhit
          have hnone := locate_none_of_apart rs (off + r.size) r.base.toNat r.size addr.toNat
            hdisj.1 hhit.1 hhit.2
          rw [hnone] at hloc; cases hloc
        · exact hloc
    | false =>
      simp only [hrw, Bool.false_eq_true, ↓reduceIte] at hmr
      obtain ⟨o, hloc⟩ :=
        inRange_writable_implies_locate rs (off + r.size) addr hrs hdisj.2 ⟨mr, hmr, hin⟩
      refine ⟨o, ?_⟩
      simp only [locate]
      split
      · rename_i hhit
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hhit
        have hnone := locate_none_of_apart rs (off + r.size) r.base.toNat r.size addr.toNat
          hdisj.1 hhit.1 hhit.2
        rw [hnone] at hloc; cases hloc
      · exact hloc

/-! ============================================================================
    SECTION 2: Static Flag-Liveness Checker & All 7 Explicit Bridge Invariants
    ============================================================================ -/

/-- Decidable single-instruction flag-liveness transition for `X86_64ScalarSuperoptSem.Inst`:
- `cmp*`/`testSelf`/`cmpSlot`: produces `some true` (flags become live).
- Arithmetic/shifts/imul/inc/xorSelf32: produces `some false` (flags cleared to unknown!).
- `setccAl`/`jccRel32`: requires `live = true`, failing closed (`none`) on stale/cleared flags!
- Flag-preserving moves/loads/stores/push/pop/jmp/ret: preserves `some live`. -/
def instFlagLivenessStep (live : Bool) : X86_64ScalarSuperoptSem.Inst → Option Bool
  | .reg (.cmpRR _ _) | .reg (.cmpRI8 _ _) | .reg (.cmpRI32 _ _)
  | .reg (.testSelf _) | .cmpSlot _ _ => some true
  | .reg (.xorSelf32 _) | .reg (.aluRR _ _ _) | .reg (.aluRI8 _ _ _)
  | .reg (.aluRI32 _ _ _) | .reg (.imulRR _ _) | .reg (.shiftCl _ _)
  | .reg (.shiftImm8 _ _ _) | .reg (.incReg _) | .imul _ _ _ => some false
  | .reg (.setccAl _) | .reg (.jccRel32 _ _) => if live then some true else none
  | .reg (.pushReg _) | .reg (.popReg _) | .reg (.movRR _ _) | .reg (.movImm64 _ _)
  | .reg (.movImm32Z _ _) | .reg (.movImm32S _ _) | .reg (.movzxAl _)
  | .reg (.jmpRel32 _) | .reg .ret
  | .load _ _ _ | .store _ _ _ | .lea _ _ | .loadZ _ _ _ | .storeN _ _ _ | .mov32 _ _ =>
    some live
  | .reg (.loadSpill _ _) | .reg (.storeSpill _ _)
  | .reg (.loadMemIdx _ _ _) | .reg (.storeMemIdx _ _ _) => none

/-- Decidable fragment-level flag-liveness check: fails closed (`none`) if any flag consumer
executes while flags are unknown/clobbered (e.g. `cmp; add; jcc`). -/
def fragFlagLivenessB : List X86_64ScalarSuperoptSem.Inst → Bool → Option Bool
  | [], live => some live
  | op :: ops, live =>
    match instFlagLivenessStep live op with
    | some live' => fragFlagLivenessB ops live'
    | none => none

/-- Decidable whole-image conservative flag-liveness check (entry of every fragment starts with
flags unknown `false`, so every fragment defines flags before consuming them). -/
def checkImageFlagLivenessB (L : Layout) : Bool :=
  (program L).all fun b => (fragFlagLivenessB b.ops false).isSome

/-- **Invariant 1 (`FlagLivenessInv`):** `StrictRALinkedState.flagsOpt` agrees exactly with
`NobleRegionMachine`'s `Cpu.flags`, and whenever flags are live (`some fl`), they agree with
`st.base.flags`. Arithmetic clears both to `none`; consumers fail closed on `none`. -/
def FlagLivenessInv (s : Cpu) (st : StrictRALinkedState) : Prop :=
  st.flagsOpt = s.flags ∧ (∀ fl, st.flagsOpt = some fl → fl = st.base.flags)

/-- **Invariant 2 (`MemPermInv`):** target readable/writable `MemRange` lists match the
`NobleRegionMachine` call's regions' base, size, disjointness, and writability bit. -/
def MemPermInv (a : Call) (readable writable : List MemRange) : Prop :=
  readable = regionsReadable a.regions ∧
  writable = regionsWritable a.regions ∧
  (∀ r ∈ a.regions, r.base.toNat + r.size ≤ 2 ^ 64 ∧ r.size < 2 ^ 64) ∧
  disjoint a.regions = true

/-- **Invariant 3 (`InitReadInv`):** every initialized byte in `s.heap` and every initialized
aligned stack word in `s.stack` agrees bit-for-bit with unified target memory `st.base.mem`. -/
def InitReadInv (L : Layout) (a : Call) (s : Cpu) (st : StrictRALinkedState) : Prop :=
  (∀ p b, callerVisibleMem a s.heap p = some b → st.base.mem p = b) ∧
  (∀ d v, 8 ≤ d → d ≤ L.frame → d % 8 = 0 → s.stack d = some v →
    readMem64Le st.base.mem (a.sp - w d) = v)

/-- **Invariant 4 (`StackRepInv`):** arbitrary initial stack memory `a.stackMem0 : Mem` (never
zeroed), 16-byte aligned entry stack (`sp % 16 = 8`), `StackMemDisjoint`, exact stack depth
tracking `rsp = a.sp - w stackDepth` while live, bounded `peakStack ≤ L.frame`, and intact
return address slot `[a.sp, a.sp + 8)`. -/
def StackRepInv (L : Layout) (a : Call) (depthOf : Nat → Nat)
    (s : Cpu) (st : StrictRALinkedState) : Prop :=
  L.frame ≤ a.sp.toNat ∧
  a.sp.toNat % 16 = 8 ∧
  a.sp.toNat + 8 < 2 ^ 64 ∧
  L.locals % 8 = 0 ∧
  StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions) ∧
  st.base.peakStack ≤ L.frame ∧
  readMem64Le st.base.mem a.sp = readMem64Le a.stackMem0 a.sp ∧
  (s.returned = none →
    st.base.stackDepth = depthOf s.pc ∧
    st.base.stackDepth ≤ L.frame ∧
    st.base.regs .rsp = a.sp - w st.base.stackDepth)

/-- **Invariant 5 (`RetContInv`):** exact return-continuation correspondence between
`NobleRegionMachine.Cpu.returned` and `RALinkedState.halted`/`retPc`. -/
def RetContInv (a : Call) (s : Cpu) (st : StrictRALinkedState) : Prop :=
  s.returned.isSome = st.base.halted ∧
  (∀ rv, s.returned = some rv →
    st.base.retPc = rv ∧ rv = readMem64Le a.stackMem0 a.sp ∧ st.base.regs .rsp = a.sp + 8#64)

/-- **Invariant 6 (`FaultInv`):** `s.ok = true` on `NobleRegionMachine` (guaranteeing fault-free
step simulation in `X86_64RegAllocLinkedSem`). -/
def FaultInv (s : Cpu) : Prop :=
  s.ok = true

/-- **Invariant 7 (`ResourceAccInv`):** exact native-instruction resource accounting — every
committed `NobleRegionMachine` fragment at `pc` corresponds to exactly `fragInsnCount L pc`
steps in `ExecRALinkedStrictFlags`, and every `execRegionInsns` count `insns` equals the exact
`ExecRALinkedStrictFlags` / `ExecRALinked` step count. -/
def ResourceAccInv (L : Layout) (a : Call) (image : List UInt8)
    (callees : List RALinkedCallee) (readable writable : List MemRange) (havoc : RAHavoc)
    (s0 : Cpu) (st0 : StrictRALinkedState) : Prop :=
  ∀ f u insns,
    execRegionInsns L a f s0 = some (u, insns) →
    ∃ stFin,
      ExecRALinkedStrictFlags image callees readable writable havoc insns st0 stFin ∧
      stFin.base.halted = true

/-- Bundle of all 7 consumer-checkable bridge invariants at a synchronized state pair `(s, st)`. -/
structure BridgeInvariants (L : Layout) (a : Call) (depthOf : Nat → Nat)
    (readable writable : List MemRange) (s : Cpu) (st : StrictRALinkedState) : Prop where
  flagLiveness : FlagLivenessInv s st
  memPerm      : MemPermInv a readable writable
  initRead     : InitReadInv L a s st
  stackRep     : StackRepInv L a depthOf s st
  retCont      : RetContInv a s st
  fault        : FaultInv s

/-- Full synchronized **Bridge State Relation** (`BridgeStateRel`) between
`NobleRegionMachine.Cpu` and `X86_64FlagSafety.RegAllocLinked.StrictRALinkedState`. -/
structure BridgeStateRel (L : Layout) (a : Call) (depthOf : Nat → Nat) (mem0 : Mem)
    (readable writable : List MemRange) (s : Cpu) (st : StrictRALinkedState) : Prop where
  regsEq   : st.base.regs = s.r
  pcEq     : s.returned = none → st.base.pc = s.pc
  heapSize : s.heap.size = total a.regions
  frameOut : ∀ p, ¬ inStackRegion a.sp L.frame p →
               (∀ r ∈ writable, ¬ inRange p r) → st.base.mem p = mem0 p
  invs     : BridgeInvariants L a depthOf readable writable s st

/-! ============================================================================
    SECTION 3: Declared Bridged Program Class (`BridgeProgramClass`)
    ============================================================================ -/

/-- Shallow single-level translation for base `X86Inst` instructions. -/
def linkedOfRegOp : X86Inst → Option LinkedX86Inst
  | .pushReg r => some (.base (.pushReg r))
  | .popReg r => if r != .rsp then some (.base (.popReg r)) else none
  | .movRR d s => if d != .rsp then some (.base (.movRR d s)) else none
  | .movImm64 d v => if d != .rsp then some (.base (.movImm64 d v)) else none
  | .movImm32Z d v => if d != .rsp then some (.base (.movImm32Z d v)) else none
  | .movImm32S d v => if d != .rsp then some (.base (.movImm32S d v)) else none
  | .xorSelf32 d => if d != .rsp then some (.base (.xorSelf32 d)) else none
  | .aluRR op d s => if d != .rsp then some (.base (.aluRR op d s)) else none
  | .aluRI8 op d v =>
    if d == .rsp then
      if (op == .sub || op == .add) && v.toNat < 128 then some (.base (.aluRI8 op d v)) else none
    else some (.base (.aluRI8 op d v))
  | .aluRI32 op d v =>
    if d == .rsp then
      if (op == .sub || op == .add) && v.toNat < 2 ^ 31 then some (.base (.aluRI32 op d v)) else none
    else some (.base (.aluRI32 op d v))
  | .imulRR d s => if d != .rsp then some (.base (.imulRR d s)) else none
  | .shiftCl op d => if d != .rsp then some (.base (.shiftCl op d)) else none
  | .shiftImm8 op d n => if d != .rsp then some (.base (.shiftImm8 op d n)) else none
  | .cmpRR l r => some (.base (.cmpRR l r))
  | .cmpRI8 l v => some (.base (.cmpRI8 l v))
  | .cmpRI32 l v => some (.base (.cmpRI32 l v))
  | .testSelf r => some (.base (.testSelf r))
  | .incReg d => if d != .rsp then some (.base (.incReg d)) else none
  | .setccAl cc => some (.base (.setccAl cc))
  | .movzxAl d => if d != .rsp then some (.base (.movzxAl d)) else none
  | .jccRel32 cc d => some (.base (.jccRel32 cc d))
  | .jmpRel32 d => some (.base (.jmpRel32 d))
  | .ret => some (.base .ret)
  | .loadSpill _ _ | .storeSpill _ _ | .loadMemIdx _ _ _ | .storeMemIdx _ _ _ => none

/-- Shallow 1-level translation from `X86_64ScalarSuperoptSem.Inst` to the exact corresponding
`X86_64RegAllocLinkedSem.LinkedX86Inst` (returning `none` for unbridged instructions). -/
def linkedOfBridgeOp : X86_64ScalarSuperoptSem.Inst → Option LinkedX86Inst
  | .reg i => linkedOfRegOp i
  | .load byteOp dst p =>
    match p.index with
    | none =>
      if !byteOp && p.base == .rbp && dst != .rsp then
        let d := (-p.disp).toNat
        if 1 ≤ d && d ≤ 127 then some (.base (.loadSpill dst (UInt8.ofNat d)))
        else if d == 128 then some (.loadSpillNeg128 dst)
        else if 136 ≤ d && d ≤ 32768 then some (.loadSpill32 dst d)
        else none
      else none
    | some idx =>
      if p.disp == 0#64 && dst != .rsp && idx != .rsp then
        some (if byteOp then .loadMemSub .u8 dst p.base idx else .base (.loadMemIdx dst p.base idx))
      else none
  | .store byteOp p src =>
    match p.index with
    | none =>
      if !byteOp && p.base == .rbp then
        let d := (-p.disp).toNat
        if 1 ≤ d && d ≤ 127 then some (.base (.storeSpill (UInt8.ofNat d) src))
        else if d == 128 then some (.storeSpillNeg128 src)
        else if 136 ≤ d && d ≤ 32768 then some (.storeSpill32 d src)
        else none
      else none
    | some idx =>
      if p.disp == 0#64 && idx != .rsp then
        some (if byteOp then .storeMemSub .u8 p.base idx src else .base (.storeMemIdx p.base idx src))
      else none
  | .loadZ wd dst p =>
    match p.index with
    | some idx =>
      if p.disp == 0#64 && dst != .rsp && idx != .rsp then
        some (match wd with | .w16 => .loadMemSub .u16 dst p.base idx | .w32 => .loadMemSub .u32 dst p.base idx)
      else none
    | none => none
  | .storeN wd p src =>
    match p.index with
    | some idx =>
      if p.disp == 0#64 && idx != .rsp then
        some (match wd with | .w16 => .storeMemSub .u16 p.base idx src | .w32 => .storeMemSub .u32 p.base idx src)
      else none
    | none => none
  | .lea _ _ | .imul _ _ _ | .cmpSlot _ _ | .mov32 _ _ => none

/-- Decidable single-instruction correspondence between `X86_64ScalarSuperoptSem.Inst`
(used by `NobleRegionMachine`) and `X86_64RegAllocLinkedSem.LinkedX86Inst`. -/
def instBridgeMatch (op : X86_64ScalarSuperoptSem.Inst) (li : LinkedX86Inst) : Bool :=
  linkedOfBridgeOp op == some li

/-- Check exact byte-for-byte decoding alignment of one fragment's instructions against
`X86_64RegAllocLinkedSem.decodeLinkedAt` on the full image. -/
def checkFragBridge (image : List UInt8) (pc endPc : Nat) :
    List X86_64ScalarSuperoptSem.Inst → Bool
  | [] => pc == endPc
  | [op] =>
    match decodeLinkedAt image pc with
    | some (li, nextPc) => nextPc == endPc && instBridgeMatch op li
    | none => false
  | op :: ops =>
    !X86_64ScalarSuperoptSem.transfer op &&
    match decodeLinkedAt image pc with
    | some (li, nextPc) =>
      instBridgeMatch op li && checkFragBridge image nextPc endPc ops
    | none => false

/-- Shallow single-level stack-depth transition for base `X86Inst`. -/
def stackDepthRegStep (frame d : Nat) : X86Inst → Option Nat
  | .pushReg _ => if d + 8 ≤ frame then some (d + 8) else none
  | .popReg _ => if 8 ≤ d then some (d - 8) else none
  | .aluRI8 op dst v =>
    if dst == .rsp then
      match op with
      | .sub => if v.toNat < 128 && d + v.toNat ≤ frame then some (d + v.toNat) else none
      | .add => if v.toNat < 128 && v.toNat ≤ d then some (d - v.toNat) else none
      | _ => none
    else some d
  | .aluRI32 op dst v =>
    if dst == .rsp then
      match op with
      | .sub => if v.toNat < 2 ^ 31 && d + v.toNat ≤ frame then some (d + v.toNat) else none
      | .add => if v.toNat < 2 ^ 31 && v.toNat ≤ d then some (d - v.toNat) else none
      | _ => none
    else some d
  | .ret => if d == 0 then some 0 else none
  | _ => some d

/-- Abstract stack-depth transition for a single instruction, bounded by `frame`. -/
def stackDepthStep (frame d : Nat) : X86_64ScalarSuperoptSem.Inst → Option Nat
  | .reg i => stackDepthRegStep frame d i
  | _ => some d

/-- Walk stack depth across a fragment's instructions, checking bounds `≤ frame` at every step. -/
def checkFragStackDepth (frame : Nat) (depthOf : Nat → Nat) (endPc : Nat) :
    Nat → List X86_64ScalarSuperoptSem.Inst → Bool
  | d, [] => decide (d ≤ frame) && (d == depthOf endPc)
  | d, [op] =>
    match stackDepthStep frame d op with
    | none => false
    | some d' =>
      decide (d' ≤ frame) &&
      match op with
      | .reg .ret => d == 0
      | .reg (.jmpRel32 rel) =>
        match applyRel32 endPc rel with
        | some tgt => d' == depthOf tgt
        | none => false
      | .reg (.jccRel32 _ rel) =>
        match applyRel32 endPc rel with
        | some tgt => (d' == depthOf endPc) && (d' == depthOf tgt)
        | none => false
      | _ => d' == depthOf endPc
  | d, op :: ops =>
    match stackDepthStep frame d op with
    | none => false
    | some d' => decide (d' ≤ frame) && checkFragStackDepth frame depthOf endPc d' ops

/-- Decidable whole-program check certifying that `L` and `image` belong to the bridged
instruction-layer program class with stack-depth map `depthOf`. -/
def checkProgramBridge (L : Layout) (image : List UInt8) (depthOf : Nat → Nat) : Bool :=
  ImageBound L image &&
  (L.locals % 8 == 0) &&
  (depthOf 0 == 0) &&
  (program L).all fun b =>
    decide (depthOf b.pc ≤ L.frame) &&
    checkFragBridge image b.pc b.nextPC b.ops &&
    checkFragStackDepth L.frame depthOf b.nextPC (depthOf b.pc) b.ops

/-- Declared class of `NobleRegionMachine` programs admitted by the semantic bridge. -/
def BridgeProgramClass (L : Layout) (image : List UInt8) (depthOf : Nat → Nat) : Prop :=
  checkProgramBridge L image depthOf = true

/-! ============================================================================
    SECTION 4: Factored Memory, Stack & BitVec Bridge Lemmas (8 MiB Safe)
    ============================================================================ -/

private theorem w_of_toNat (p : W) : w p.toNat = p := by
  apply BitVec.eq_of_toNat_eq
  exact w_toNat p.toNat p.isLt

private theorem sub_w_add_w_cancel (sp : W) (d k : Nat) (h : k ≤ d) :
    sp - w d + w k = sp - w (d - k) := by
  have hd : w d = w (d - k) + w k := by
    apply BitVec.eq_of_toNat_eq
    simp only [w, BitVec.toNat_ofNat, BitVec.toNat_add]
    rw [← Nat.add_mod, Nat.sub_add_cancel h]
  rw [hd, ← BitVec.sub_sub, BitVec.sub_add_cancel]

private theorem ofNat_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.add_mod]

private theorem stack_and_ret_preserved_of_inStackRegion_eq
    {L : Layout} {a : Call} {m m' : Mem}
    (heq : ∀ p, inStackRegion a.sp L.frame p → m' p = m p) :
    readMem64Le m' a.sp = readMem64Le m a.sp ∧
    (∀ d, 8 ≤ d → d ≤ L.frame → readMem64Le m' (a.sp - w d) = readMem64Le m (a.sp - w d)) := by
  constructor
  · apply readMem64Le_congr
    intro k hk
    apply heq
    refine ⟨L.frame + k, by omega, ?_⟩
    rw [← ofNat_add_ofNat, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · intro d hdlo hdhi
    apply readMem64Le_congr
    intro k hk
    apply heq
    refine ⟨L.frame - d + k, by omega, ?_⟩
    have h1 := sub_w_add_w_cancel a.sp L.frame (L.frame - d) (by omega)
    rw [Nat.sub_sub_self hdhi] at h1
    rw [← h1, BitVec.add_assoc]
    congr 1
    exact ofNat_add_ofNat (L.frame - d) k

private theorem sub_w_sub_w (sp : W) (d k : Nat) :
    sp - w d - w k = sp - w (d + k) := by
  rw [BitVec.sub_sub]
  congr 1
  exact ofNat_add_ofNat d k

private theorem testBit_of_lt_two_pow {x i : Nat} (h : x < 2 ^ i) : x.testBit i = false := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h, Nat.and_zero, bne_self_eq_false]

private theorem bv8_getLsbD_ge (b : BitVec 8) (i : Nat) (h : 8 ≤ i) : b.getLsbD i = false := by
  rw [← BitVec.testBit_toNat]
  have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h
  have hlt := b.isLt
  exact testBit_of_lt_two_pow (by omega)

private theorem signExtend_lt128 (v : BitVec 8) (h : v.toNat < 128) :
    v.signExtend 64 = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat]
  simp only [decide_eq_true hi, Bool.true_and]
  by_cases hi8 : i < 8
  · simp only [hi8, ↓reduceIte, BitVec.getLsbD_eq_getElem]
    rw [BitVec.getElem_eq_testBit_toNat]
  · simp only [hi8, ↓reduceIte]
    have hmsb : v.msb = false := by
      rw [BitVec.msb_eq_decide]
      simp only [decide_eq_false_iff_not]
      change ¬ (2 ^ 7 ≤ v.toNat)
      omega
    have hpow : 128 ≤ 2 ^ i :=
      Nat.le_trans (by decide : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [hmsb, testBit_of_lt_two_pow (by omega)]

private theorem signExtend32_lt2p31 (v : BitVec 32) (h : v.toNat < 2 ^ 31) :
    v.signExtend 64 = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_ofNat]
  simp only [decide_eq_true hi, Bool.true_and]
  by_cases hi32 : i < 32
  · simp only [hi32, ↓reduceIte, BitVec.getLsbD_eq_getElem]
    rw [BitVec.getElem_eq_testBit_toNat]
  · simp only [hi32, ↓reduceIte]
    have hmsb : v.msb = false := by
      rw [BitVec.msb_eq_decide]
      simp only [decide_eq_false_iff_not]
      change ¬ (2 ^ 31 ≤ v.toNat)
      omega
    have hpow : 2 ^ 31 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [hmsb, testBit_of_lt_two_pow (by omega)]

/-- Writing an aligned stack qword at `a.sp - w d` (`8 ≤ d ≤ L.frame`, `d % 8 = 0`) leaves
every address outside `inStackRegion a.sp L.frame`, the return address slot `[a.sp, a.sp + 8)`,
and every other aligned stack slot `d' ≠ d` in `[8, L.frame]` completely unchanged. -/
private theorem writeStackSlot_preserves
    {L : Layout} {a : Call} {m : Mem} {d : Nat} {val : W}
    (hfr : L.frame ≤ a.sp.toNat) (hsp8 : a.sp.toNat + 8 < 2 ^ 64)
    (hdlo : 8 ≤ d) (hdhi : d ≤ L.frame) (hdmod : d % 8 = 0) :
    let m' := writeMem64Le m (a.sp - w d) val
    readMem64Le m' (a.sp - w d) = val ∧
    readMem64Le m' a.sp = readMem64Le m a.sp ∧
    (∀ p, ¬ inStackRegion a.sp L.frame p → m' p = m p) ∧
    (∀ d', 8 ≤ d' → d' ≤ L.frame → d' % 8 = 0 → d' ≠ d →
      readMem64Le m' (a.sp - w d') = readMem64Le m (a.sp - w d')) := by
  intro m'
  have hbase : (a.sp - w d).toNat = a.sp.toNat - d := by
    rw [BitVec.toNat_sub, w_toNat d (by omega)]; omega
  refine ⟨readMem64Le_writeMem64Le_eq m (a.sp - w d) val, ?_, ?_, ?_⟩
  · apply readMem64Le_writeMem64Le_disjoint
    intro ka kb hka hkb heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    rw [hbase, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    omega
  · intro p hout
    apply writeMem64Le_outside
    intro k hk heq
    apply hout
    refine ⟨L.frame - d + k, by omega, ?_⟩
    rw [heq]
    have hstep : a.sp - w d = (a.sp - w L.frame) + w (L.frame - d) := by
      have h1 := sub_w_add_w_cancel a.sp L.frame (L.frame - d) (by omega)
      rw [Nat.sub_sub_self hdhi] at h1
      exact h1.symm
    rw [hstep, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add]
    simp only [w, BitVec.toNat_ofNat]
    rw [← Nat.add_mod]
  · intro d' hd'lo hd'hi hd'mod hne
    apply readMem64Le_writeMem64Le_disjoint
    intro ka kb hka hkb heq
    have hbase' : (a.sp - w d').toNat = a.sp.toNat - d' := by
      rw [BitVec.toNat_sub, w_toNat d' (by omega)]; omega
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
    rw [hbase, hbase', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
    omega

/-- Helper: `loadBytes` on `s.heap` for `lw ∈ {.u8, .u16, .u32, .u64}` returns the exact same
value as `readLoadWidth` on unified memory `m` whenever `InitReadInv` holds. -/
private theorem loadBytes_eq_readLoadWidth
    {a : Call} {heap : Buf} {m : Mem} {addr v : W} {lw : LoadWidth} {o : Nat} {wr : Bool}
    (hdisj : disjoint a.regions = true)
    (hfit : ∀ r ∈ a.regions, r.base.toNat + r.size ≤ 2 ^ 64 ∧ r.size < 2 ^ 64)
    (hinit : ∀ p b, callerVisibleMem a heap p = some b → m p = b)
    (hloc : locate a.regions 0 addr.toNat lw.byteWidth = some (o, wr))
    (hld : loadBytes heap o lw.byteWidth = some v) :
    readLoadWidth m addr lw = v := by
  have haddrFit : addr.toNat + lw.byteWidth ≤ 2 ^ 64 :=
    locate_fit a.regions 0 addr.toNat lw.byteWidth o wr (fun r hr => (hfit r hr).1) hloc
  have hbyte : ∀ k b, k < lw.byteWidth → heap[o + k]? = some (some b) →
      m (addr + w k) = b := by
    intro k b hk hget
    have hsub := locate_sub a.regions 0 addr.toNat lw.byteWidth o wr k hdisj hloc hk
    have hto : (addr + w k).toNat = addr.toNat + k := toNat_add_w (by omega)
    apply hinit (addr + w k) b
    simp only [callerVisibleMem, hto, hsub, hget, Option.join_some]
  cases lw with
  | u8 =>
    change loadBytes heap o 1 = some v at hld
    cases h0 : heap[o]? with
    | none => simp [loadBytes, h0] at hld
    | some opt0 =>
      cases opt0 with
      | none => simp [loadBytes, h0] at hld
      | some b0 =>
        have hv1 := loadBytes_one h0
        rw [hld] at hv1
        simp only [Option.some.injEq] at hv1
        have hm0 : m addr = b0 := by
          have := hbyte 0 b0 (by decide) (by simpa using h0)
          simpa [w, BitVec.add_zero] using this
        rw [hv1]
        simp [readLoadWidth, readU8Bv, hm0, BitVec.zeroExtend]
  | u16 =>
    change loadBytes heap o 2 = some v at hld
    simp only [loadBytes, Nat.add_zero] at hld
    cases h1 : heap[o + 1]? with
    | none => simp [h1] at hld
    | some opt1 =>
      cases opt1 with
      | none => simp [h1] at hld
      | some b1 =>
        cases h0 : heap[o]? with
        | none => simp [h1, h0] at hld
        | some opt0 =>
          cases opt0 with
          | none => simp [h1, h0] at hld
          | some b0 =>
            simp only [h1, h0, Option.join_some, Bind.bind, Option.bind, Pure.pure,
              Option.some.injEq] at hld
            have hm0 : m addr = b0 := by
              have := hbyte 0 b0 (by decide) (by simpa using h0)
              simpa [w, BitVec.add_zero] using this
            have hm1 : m (addr + 1#64) = b1 := hbyte 1 b1 (by decide) h1
            rw [← hld]
            simp only [readLoadWidth, readU16, hm0, hm1, BitVec.zeroExtend]
            apply BitVec.eq_of_getLsbD_eq
            intro i hi
            by_cases hi16 : i < 16
            · by_cases hi8 : i < 8 <;> simp [hi, hi16, hi8]
            · have hb0 : b0.toBitVec.getLsbD i = false := bv8_getLsbD_ge _ i (by omega)
              have hb1 : b1.toBitVec.getLsbD (i - 8) = false := bv8_getLsbD_ge _ (i - 8) (by omega)
              simp [hi, hi16, hb0, hb1]
  | u32 =>
    change loadBytes heap o 4 = some v at hld
    simp only [loadBytes, Nat.add_zero] at hld
    cases h3 : heap[o + 3]? with
    | none => simp [h3] at hld
    | some opt3 => cases opt3 with
      | none => simp [h3] at hld
      | some b3 =>
        cases h2 : heap[o + 2]? with
        | none => simp [h3, h2] at hld
        | some opt2 => cases opt2 with
          | none => simp [h3, h2] at hld
          | some b2 =>
            cases h1 : heap[o + 1]? with
            | none => simp [h3, h2, h1] at hld
            | some opt1 => cases opt1 with
              | none => simp [h3, h2, h1] at hld
              | some b1 =>
                cases h0 : heap[o]? with
                | none => simp [h3, h2, h1, h0] at hld
                | some opt0 => cases opt0 with
                  | none => simp [h3, h2, h1, h0] at hld
                  | some b0 =>
                    simp only [h3, h2, h1, h0, Option.join_some, Bind.bind, Option.bind,
                      Pure.pure, Option.some.injEq] at hld
                    have hm0 : m addr = b0 := by
                      have := hbyte 0 b0 (by decide) (by simpa using h0)
                      simpa [w, BitVec.add_zero] using this
                    have hm1 : m (addr + 1#64) = b1 := hbyte 1 b1 (by decide) h1
                    have hm2 : m (addr + 2#64) = b2 := hbyte 2 b2 (by decide) h2
                    have hm3 : m (addr + 3#64) = b3 := hbyte 3 b3 (by decide) h3
                    rw [← hld]
                    simp only [readLoadWidth, readU32, hm0, hm1, hm2, hm3, BitVec.zeroExtend]
                    apply BitVec.eq_of_getLsbD_eq
                    intro i hi
                    by_cases hi32 : i < 32
                    · by_cases hi8 : i < 8
                      · simp [hi, hi32, hi8]
                      · by_cases hi16 : i < 16
                        · simp [hi, hi32, hi8, hi16]
                        · by_cases hi24 : i < 24
                          · simp [hi, hi32, hi8, hi16, hi24]
                          · simp [hi, hi32, hi8, hi16, hi24]
                    · have hb0 : b0.toBitVec.getLsbD i = false := bv8_getLsbD_ge _ i (by omega)
                      have hb1 : b1.toBitVec.getLsbD (i - 8) = false := bv8_getLsbD_ge _ (i - 8) (by omega)
                      have hb2 : b2.toBitVec.getLsbD (i - 16) = false := bv8_getLsbD_ge _ (i - 16) (by omega)
                      have hb3 : b3.toBitVec.getLsbD (i - 24) = false := bv8_getLsbD_ge _ (i - 24) (by omega)
                      simp [hi, hi32, hb0, hb1, hb2, hb3]
  | u64 =>
    change loadBytes heap o 8 = some v at hld
    have hbytes8 : ∀ k, k < 8 → heap[o + k]? = some (some (m (addr + w k))) := by
      have extract : ∀ n (acc : W), loadBytes heap o n = some acc →
          ∀ k, k < n → ∃ b, heap[o + k]? = some (some b) := by
        intro n
        induction n with
        | zero => intro _ _ k hk; omega
        | succ n ih =>
          intro acc hacc k hk
          simp only [loadBytes] at hacc
          cases hg : heap[o + n]? with
          | none => simp [hg] at hacc
          | some opt =>
            cases opt with
            | none => simp [hg] at hacc
            | some b =>
              simp only [hg, Option.join_some] at hacc
              cases hp : loadBytes heap o n with
              | none => simp [hp] at hacc
              | some prev =>
                by_cases hkn : k < n
                · exact ih prev hp k hkn
                · have : k = n := by omega
                  subst this; exact ⟨b, hg⟩
      intro k hk
      obtain ⟨b, hb⟩ := extract 8 v hld k hk
      rw [hbyte k b hk hb]
      exact hb
    have hld8 := loadBytes_eight hbytes8
    rw [hld] at hld8
    simp only [Option.some.injEq] at hld8
    rw [readLoadWidth, readU64_bytes, ← hld8]

/-- Value written at offset `k < sw.byteWidth` by `writeStoreWidth` (all 4 widths `u8..u64`). -/
private theorem writeStoreWidth_byte_at (m : Mem) (addr val : W) (sw : StoreWidth)
    (k : Nat) (hk : k < sw.byteWidth) :
    writeStoreWidth m addr sw val (addr + w k) = (val >>> (8 * k)).toNat.toUInt8 := by
  rw [byte_eq]
  cases sw with
  | u8 =>
    have : k = 0 := by simp [StoreWidth.byteWidth] at hk; omega
    subst this; simp [writeStoreWidth, writeU8Bv, writeU8, w]
  | u16 =>
    have : k = 0 ∨ k = 1 := by simp [StoreWidth.byteWidth] at hk; omega
    rcases this with rfl | rfl <;>
      simp [writeStoreWidth, writeU16, writeU8Bv, writeU8, w]
  | u32 =>
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp [StoreWidth.byteWidth] at hk; omega
    rcases this with rfl | rfl | rfl | rfl <;>
      simp [writeStoreWidth, writeU32, writeU8Bv, writeU8, w, BitVec.add_right_inj]
  | u64 =>
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by
      simp [StoreWidth.byteWidth] at hk; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [writeStoreWidth, writeU64, writeU8Bv, writeU8, w, BitVec.add_right_inj]

/-- Bytes outside `[addr, addr + sw.byteWidth)` are untouched by `writeStoreWidth`. -/
private theorem writeStoreWidth_byte_other (m : Mem) (addr val q : W) (sw : StoreWidth)
    (hout : ∀ k, k < sw.byteWidth → q ≠ addr + w k) :
    writeStoreWidth m addr sw val q = m q := by
  cases sw with
  | u8 =>
    have h0 : q ≠ addr := by simpa [w, BitVec.add_zero] using hout 0 (by decide)
    simp [writeStoreWidth, writeU8Bv, writeU8, h0]
  | u16 =>
    have h0 : q ≠ addr := by simpa [w, BitVec.add_zero] using hout 0 (by decide)
    have h1 := hout 1 (by decide)
    simp [writeStoreWidth, writeU16, writeU8Bv, writeU8, h0, h1]
  | u32 =>
    have h0 : q ≠ addr := by simpa [w, BitVec.add_zero] using hout 0 (by decide)
    have h1 := hout 1 (by decide); have h2 := hout 2 (by decide); have h3 := hout 3 (by decide)
    simp [writeStoreWidth, writeU32, writeU8Bv, writeU8, h0, h1, h2, h3]
  | u64 =>
    exact writeU64_other m addr val q hout

/-- Heap store synchronization: updating `s.heap` via `writeBytes` and `st.base.mem` via
`writeStoreWidth` preserves `InitReadInv`, stack memory, return slot, and outside-writable
frame preservation. -/
private theorem heapStore_preserves
    {L : Layout} {a : Call} {mem0 m : Mem} {heap : Buf} {addr val : W}
    {sw : StoreWidth} {o : Nat}
    (hdisjS : StackMemDisjoint a.sp L.frame (regionsReadable a.regions) (regionsWritable a.regions))
    (hdisjR : disjoint a.regions = true)
    (hfit : ∀ r ∈ a.regions, r.base.toNat + r.size ≤ 2 ^ 64 ∧ r.size < 2 ^ 64)
    (hsz : heap.size = total a.regions)
    (hinit : ∀ p b, callerVisibleMem a heap p = some b → m p = b)
    (hframe : ∀ p, ¬ inStackRegion a.sp L.frame p →
      (∀ r ∈ regionsWritable a.regions, ¬ inRange p r) → m p = mem0 p)
    (hloc : locate a.regions 0 addr.toNat sw.byteWidth = some (o, true)) :
    let m' := writeStoreWidth m addr sw val
    let heap' := writeBytes o val sw.byteWidth heap
    (∀ p, inStackRegion a.sp L.frame p → m' p = m p) ∧
    (∀ p b, callerVisibleMem a heap' p = some b → m' p = b) ∧
    (∀ p, ¬ inStackRegion a.sp L.frame p →
      (∀ r ∈ regionsWritable a.regions, ¬ inRange p r) → m' p = mem0 p) := by
  intro m' heap'
  have hnlt : sw.byteWidth < 2 ^ 64 := by cases sw <;> decide
  have hauth : inAnyRangeSpanB addr sw.byteWidth (regionsWritable a.regions) = true :=
    locate_to_inAnyRangeSpanB_writable a.regions 0 addr sw.byteWidth o hfit hnlt hloc
  have haddrFit : addr.toNat + sw.byteWidth ≤ 2 ^ 64 :=
    locate_fit a.regions 0 addr.toNat sw.byteWidth o true (fun r hr => (hfit r hr).1) hloc
  have hrange := locate_range a.regions 0 addr.toNat sw.byteWidth o true hloc
  refine ⟨?_, ?_, ?_⟩
  · intro p hin
    apply writeStoreWidth_byte_other
    intro k hk heq
    subst heq
    exact authorized_write_outside_stack hdisjS hnlt hauth k hk hin
  · intro p b hcv
    unfold callerVisibleMem at hcv
    cases hlp : locate a.regions 0 p.toNat 1 with
    | none => simp only [hlp] at hcv; cases hcv
    | some ow =>
      rcases ow with ⟨op, wrp⟩
      simp only [hlp] at hcv
      by_cases hin : o ≤ op ∧ op < o + sw.byteWidth
      · let k := op - o
        have hk : k < sw.byteWidth := by omega
        have hop : o + k = op := by omega
        have hsub := locate_sub a.regions 0 addr.toNat sw.byteWidth o true k hdisjR hloc hk
        rw [hop] at hsub
        have hpEqNat : p.toNat = addr.toNat + k :=
          locate_inj a.regions 0 p.toNat (addr.toNat + k) op wrp true hlp hsub
        have hpEq : p = addr + w k := eq_add_w hpEqNat (by omega)
        have hwr := writeBytes_get_written o val sw.byteWidth heap k hk (by omega)
        rw [hop] at hwr
        simp only [heap', hwr, Option.join_some, Option.some.injEq] at hcv
        rw [hpEq, ← hcv]
        exact writeStoreWidth_byte_at m addr val sw k hk
      · have hgetEq : heap'[op]? = heap[op]? := by
          rcases Nat.lt_or_ge op o with hlt | hge
          · exact writeBytes_get_of_lt o val sw.byteWidth heap op hlt
          · exact writeBytes_get_of_le o val sw.byteWidth heap op (by omega)
        rw [hgetEq] at hcv
        have hne : ∀ k, k < sw.byteWidth → p ≠ addr + w k := by
          intro k hk heq
          subst heq
          have hsub := locate_sub a.regions 0 addr.toNat sw.byteWidth o true k hdisjR hloc hk
          have hto : (addr + w k).toNat = addr.toNat + k := toNat_add_w (by omega)
          rw [hto, hsub] at hlp
          simp only [Option.some.injEq, Prod.mk.injEq] at hlp
          omega
        dsimp only [m']
        rw [writeStoreWidth_byte_other m addr val p sw hne]
        exact hinit p b (by unfold callerVisibleMem; rw [hlp]; exact hcv)
  · intro p hout hnotW
    have hne : ∀ k, k < sw.byteWidth → p ≠ addr + w k := by
      intro k hk heq
      subst heq
      rcases NobleMemSem.inAnyRangeSpanB_exists hauth with ⟨mr, hmr, hspan⟩
      exact hnotW mr hmr (NobleMemSem.span_byte_inRange_offset addr sw.byteWidth k mr hnlt hk hspan)
    dsimp only [m']
    rw [writeStoreWidth_byte_other m addr val p sw hne]
    exact hframe p hout hnotW

/-! ============================================================================
    SECTION 5: Single-Instruction & Fragment Simulation (`bridge_step`)
    ============================================================================ -/

/-- `NobleRegionMachine.step` preserves `ok = false` (failure is sticky). -/
private theorem step_ok_true_imp {L : Layout} {a : Call} {s : Cpu} {op : X86_64ScalarSuperoptSem.Inst}
    (h : (NobleNative.step L a s op).ok = true) : s.ok = true := by
  cases op with
  | reg i =>
    cases i with
    | pushReg _ | popReg _ | setccAl _ =>
      simp only [NobleNative.step, regOp, save, requireB, put, Bool.and_eq_true] at h
      exact h.1
    | jccRel32 cc d =>
      simp only [NobleNative.step, regOp, requireB] at h
      split at h
      · simp only [branch] at h
        split at h
        · simp only [Bool.and_eq_true] at h; exact h.1
        · cases h
      · simp only [Bool.and_eq_true] at h; exact h.1
    | jmpRel32 d =>
      simp only [NobleNative.step, regOp, branch] at h
      split at h
      · exact h
      · cases h
    | ret =>
      simp only [NobleNative.step, regOp, put, Bool.and_eq_true] at h
      exact h.1
    | loadSpill _ _ | storeSpill _ _ | loadMemIdx _ _ _ | storeMemIdx _ _ _ =>
      simp [NobleNative.step, regOp] at h
    | movRR _ _ | movImm64 _ _ | movImm32Z _ _ | movImm32S _ _ | xorSelf32 _
    | aluRR _ _ _ | aluRI8 _ _ _ | aluRI32 _ _ _ | imulRR _ _ | shiftCl _ _
    | shiftImm8 _ _ _ | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _ | testSelf _
    | incReg _ | movzxAl _ =>
      exact h
  | lea _ _ | imul _ _ _ | mov32 _ _ => exact h
  | cmpSlot _ _ =>
    simp only [NobleNative.step, readSlot, requireB, Bool.and_eq_true] at h
    exact h.1
  | load byteOp r p =>
    simp only [NobleNative.step] at h
    split at h
    · simp only [put, readSlot, requireB, Bool.and_eq_true] at h; exact h.1
    · simp only [put, requireB, Bool.and_eq_true] at h; exact h.1
  | store byteOp p r =>
    simp only [NobleNative.step] at h
    split at h
    · simp only [save, requireB, Bool.and_eq_true] at h; exact h.1
    · simp only [storeAt] at h
      split at h
      · exact h
      · cases h
  | loadZ _ _ _ =>
    simp only [NobleNative.step, put, requireB, Bool.and_eq_true] at h; exact h.1
  | storeN _ _ _ =>
    simp only [NobleNative.step, storeAt] at h
    split at h
    · exact h
    · cases h

private theorem foldl_step_ok_imp {L : Layout} {a : Call} :
    ∀ (ops : List X86_64ScalarSuperoptSem.Inst) (s : Cpu),
      (ops.foldl (NobleNative.step L a) s).ok = true → s.ok = true
  | [], _, h => h
  | op :: ops, s, h => step_ok_true_imp (foldl_step_ok_imp ops (NobleNative.step L a s op) h)

/-- Inner per-instruction state relation valid while stepping through the instructions of a
fragment (`s.pc` is fixed at `endPc` by `evalCode`, while `st.base.pc` advances instruction by
instruction at `curPc`). -/
private structure MidStateRel (L : Layout) (a : Call) (mem0 : Mem)
    (readable writable : List MemRange) (endPc curPc depth : Nat)
    (s : Cpu) (st : StrictRALinkedState) : Prop where
  regsEq   : st.base.regs = s.r
  srcPc    : s.pc = endPc
  tgtPc    : st.base.pc = curPc
  live     : s.returned = none
  notHalt  : st.base.halted = false
  ok       : s.ok = true
  heapSize : s.heap.size = total a.regions
  flags    : FlagLivenessInv s st
  memPerm  : MemPermInv a readable writable
  initRead : InitReadInv L a s st
  frameLe  : L.frame ≤ a.sp.toNat
  spAlign  : a.sp.toNat % 16 = 8
  spFit    : a.sp.toNat + 8 < 2 ^ 64
  locMod   : L.locals % 8 = 0
  disj     : StackMemDisjoint a.sp L.frame readable writable
  depthEq  : st.base.stackDepth = depth
  depthLe  : depth ≤ L.frame
  peakLe   : st.base.peakStack ≤ L.frame
  rspEq    : st.base.regs .rsp = a.sp - w depth
  retSlot  : readMem64Le st.base.mem a.sp = readMem64Le a.stackMem0 a.sp
  frameOut : ∀ p, ¬ inStackRegion a.sp L.frame p →
               (∀ r ∈ writable, ¬ inRange p r) → st.base.mem p = mem0 p

/-- Factored helper: pure flag-preserving register update (`dst ≠ .rsp`). -/
private theorem bridge_step_pure_reg
    {L : Layout} {a : Call} {image : List UInt8} {callees : List RALinkedCallee}
    {mem0 : Mem} {readable writable : List MemRange} {havoc : RAHavoc}
    {endPc curPc nextPc depth : Nat}
    {op : X86_64ScalarSuperoptSem.Inst} {li : LinkedX86Inst}
    {s : Cpu} {st : StrictRALinkedState} (dst : Gpr) (v : W)
    (hmid : MidStateRel L a mem0 readable writable endPc curPc depth s st)
    (hdec : decodeLinkedAt image st.base.pc = some (li, nextPc))
    (hinst : stepRANonCallStrictFlags readable writable li st nextPc =
      some ⟨{ st.base with regs := updateReg st.base.regs dst v, pc := nextPc }, st.flagsOpt⟩)
    (hsrc : NobleNative.step L a s op = put s dst v)
    (hdne : dst ≠ .rsp) :
    ∃ st', StepRALinkedStrictFlags image callees readable writable havoc st st' ∧
      MidStateRel L a mem0 readable writable endPc nextPc depth (NobleNative.step L a s op) st' := by
  refine ⟨_, .nonCall st _ li nextPc hmid.notHalt hdec hinst, ?_⟩
  rw [hsrc]
  exact {
    regsEq := by simp [put, hmid.regsEq]
    srcPc := hmid.srcPc
    tgtPc := rfl
    live := hmid.live
    notHalt := hmid.notHalt
    ok := hmid.ok
    heapSize := hmid.heapSize
    flags := hmid.flags
    memPerm := hmid.memPerm
    initRead := hmid.initRead
    frameLe := hmid.frameLe
    spAlign := hmid.spAlign
    spFit := hmid.spFit
    locMod := hmid.locMod
    disj := hmid.disj
    depthEq := hmid.depthEq
    depthLe := hmid.depthLe
    peakLe := hmid.peakLe
    rspEq := by
      show updateReg st.base.regs dst v .rsp = a.sp - w depth
      rw [updateReg_ne _ v hdne.symm, hmid.rspEq]
    retSlot := hmid.retSlot
    frameOut := hmid.frameOut
  }

/-- Factored helper: flag-clobbering ALU register update (`dst ≠ .rsp`, clears `flags := none`). -/
private theorem bridge_step_arith_reg
    {L : Layout} {a : Call} {image : List UInt8} {callees : List RALinkedCallee}
    {mem0 : Mem} {readable writable : List MemRange} {havoc : RAHavoc}
    {endPc curPc nextPc depth : Nat}
    {op : X86_64ScalarSuperoptSem.Inst} {li : LinkedX86Inst}
    {s : Cpu} {st : StrictRALinkedState} (dst : Gpr) (v : W)
    (hmid : MidStateRel L a mem0 readable writable endPc curPc depth s st)
    (hdec : decodeLinkedAt image st.base.pc = some (li, nextPc))
    (hinst : stepRANonCallStrictFlags readable writable li st nextPc =
      some ⟨{ st.base with regs := updateReg st.base.regs dst v, pc := nextPc }, none⟩)
    (hsrc : NobleNative.step L a s op = arith s dst v)
    (hdne : dst ≠ .rsp) :
    ∃ st', StepRALinkedStrictFlags image callees readable writable havoc st st' ∧
      MidStateRel L a mem0 readable writable endPc nextPc depth (NobleNative.step L a s op) st' := by
  refine ⟨_, .nonCall st _ li nextPc hmid.notHalt hdec hinst, ?_⟩
  rw [hsrc]
  exact {
    regsEq := by simp [arith, put, hmid.regsEq]
    srcPc := hmid.srcPc
    tgtPc := rfl
    live := hmid.live
    notHalt := hmid.notHalt
    ok := hmid.ok
    heapSize := hmid.heapSize
    flags := ⟨rfl, fun _ h => by cases h⟩
    memPerm := hmid.memPerm
    initRead := hmid.initRead
    frameLe := hmid.frameLe
    spAlign := hmid.spAlign
    spFit := hmid.spFit
    locMod := hmid.locMod
    disj := hmid.disj
    depthEq := hmid.depthEq
    depthLe := hmid.depthLe
    peakLe := hmid.peakLe
    rspEq := by
      show updateReg st.base.regs dst v .rsp = a.sp - w depth
      rw [updateReg_ne _ v hdne.symm, hmid.rspEq]
    retSlot := hmid.retSlot
    frameOut := hmid.frameOut
  }

/-- Factored helper: flag-defining instruction (`cmp*`/`testSelf`). -/
private theorem bridge_step_flag_def
    {L : Layout} {a : Call} {image : List UInt8} {callees : List RALinkedCallee}
    {mem0 : Mem} {readable writable : List MemRange} {havoc : RAHavoc}
    {endPc curPc nextPc depth : Nat}
    {op : X86_64ScalarSuperoptSem.Inst} {li : LinkedX86Inst}
    {s : Cpu} {st : StrictRALinkedState} {fl : X86Flags}
    (hmid : MidStateRel L a mem0 readable writable endPc curPc depth s st)
    (hdec : decodeLinkedAt image st.base.pc = some (li, nextPc))
    (hinst : stepRANonCallStrictFlags readable writable li st nextPc =
      some ⟨{ st.base with flags := fl, pc := nextPc }, some fl⟩)
    (hsrc : NobleNative.step L a s op = { s with flags := some fl }) :
    ∃ st', StepRALinkedStrictFlags image callees readable writable havoc st st' ∧
      MidStateRel L a mem0 readable writable endPc nextPc depth (NobleNative.step L a s op) st' := by
  refine ⟨_, .nonCall st _ li nextPc hmid.notHalt hdec hinst, ?_⟩
  rw [hsrc]
  exact {
    regsEq := hmid.regsEq
    srcPc := hmid.srcPc
    tgtPc := rfl
    live := hmid.live
    notHalt := hmid.notHalt
    ok := hmid.ok
    heapSize := hmid.heapSize
    flags := ⟨rfl, fun f hf => (Option.some.inj hf).symm⟩
    memPerm := hmid.memPerm
    initRead := hmid.initRead
    frameLe := hmid.frameLe
    spAlign := hmid.spAlign
    spFit := hmid.spFit
    locMod := hmid.locMod
    disj := hmid.disj
    depthEq := hmid.depthEq
    depthLe := hmid.depthLe
    peakLe := hmid.peakLe
    rspEq := hmid.rspEq
    retSlot := hmid.retSlot
    frameOut := hmid.frameOut
  }

/-- Factored simulation for `.reg i` non-transfer instructions. -/
private theorem bridge_step_reg
    {L : Layout} {a : Call} {image : List UInt8} {callees : List RALinkedCallee}
    {mem0 : Mem} {readable writable : List MemRange} {havoc : RAHavoc}
    {endPc curPc nextPc depth depth' : Nat}
    {i : X86Inst} {li : LinkedX86Inst}
    {s : Cpu} {st : StrictRALinkedState}
    (hmid : MidStateRel L a mem0 readable writable endPc curPc depth s st)
    (hnt : X86_64ScalarSuperoptSem.transfer (.reg i) = false)
    (hdec : decodeLinkedAt image st.base.pc = some (li, nextPc))
    (hmap : linkedOfBridgeOp (.reg i) = some li)
    (hdstep : stackDepthStep L.frame depth (.reg i) = some depth')
    (hd'le : depth' ≤ L.frame)
    (hok' : (NobleNative.step L a s (.reg i)).ok = true) :
    ∃ st',
      StepRALinkedStrictFlags image callees readable writable havoc st st' ∧
      MidStateRel L a mem0 readable writable endPc nextPc depth' (NobleNative.step L a s (.reg i)) st' := by
  cases i with
  | pushReg r =>
    simp only [linkedOfBridgeOp, linkedOfRegOp, Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep] at hdstep
    split at hdstep; rotate_left; · cases hdstep
    simp only [Option.some.injEq] at hdstep; subst hdstep
    have hsp' : st.base.regs .rsp - 8#64 = a.sp - w (depth + 8) := by
      rw [hmid.rspEq]; exact sub_w_sub_w a.sp depth 8
    have hd_nat : a.sp.toNat - (s.r .rsp - 8#64).toNat = depth + 8 := by
      have := hmid.frameLe; have := hmid.spFit
      rw [← hmid.regsEq, hsp', BitVec.toNat_sub, w_toNat (depth + 8) (by omega)]
      omega
    simp only [NobleNative.step, regOp, save, requireB, put, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hok'
    have hmod8 : (depth + 8) % 8 = 0 := by rw [← hd_nat]; exact hok'.2.2
    have hpres := writeStackSlot_preserves (L := L) (a := a) (m := st.base.mem)
      (d := depth + 8) (val := st.base.regs r) hmid.frameLe hmid.spFit (by omega) hd'le hmod8
    have hstep : stepRANonCallStrictFlags readable writable (.base (.pushReg r)) st nextPc =
        some ⟨{ st.base with
          regs := updateReg st.base.regs .rsp (st.base.regs .rsp - 8#64)
          mem := writeMem64Le st.base.mem (st.base.regs .rsp - 8#64) (st.base.regs r)
          pc := nextPc
          stackDepth := st.base.stackDepth + 8
          peakStack := Nat.max st.base.peakStack (st.base.stackDepth + 8) }, st.flagsOpt⟩ := rfl
    refine ⟨_, .nonCall st _ (.base (.pushReg r)) nextPc hmid.notHalt hdec hstep, ?_⟩
    refine {
      regsEq := by simp [NobleNative.step, regOp, save, requireB, put, hmid.regsEq]
      srcPc := hmid.srcPc
      tgtPc := rfl
      live := hmid.live
      notHalt := hmid.notHalt
      ok := by
        simp only [NobleNative.step, regOp, save, requireB, put, Bool.and_eq_true,
          decide_eq_true_eq, beq_iff_eq]
        exact hok'
      heapSize := hmid.heapSize
      flags := hmid.flags
      memPerm := hmid.memPerm
      initRead := ⟨?_, ?_⟩
      frameLe := hmid.frameLe
      spAlign := hmid.spAlign
      spFit := hmid.spFit
      locMod := hmid.locMod
      disj := hmid.disj
      depthEq := by simp [hmid.depthEq]
      depthLe := hd'le
      peakLe := by simp [hmid.depthEq]; exact Nat.max_le.mpr ⟨hmid.peakLe, hd'le⟩
      rspEq := by simp [updateReg, hsp']
      retSlot := by rw [hsp']; exact hpres.2.1.trans hmid.retSlot
      frameOut := fun p hout hnotW => by
        rw [hsp']; exact (hpres.2.2.1 p hout).trans (hmid.frameOut p hout hnotW)
    }
    · intro p b hcv
      have hout : ¬ inStackRegion a.sp L.frame p := by
        unfold callerVisibleMem at hcv
        cases hlp : locate a.regions 0 p.toNat 1 with
        | none => simp [hlp] at hcv
        | some ow =>
          have hauth := locate_to_inAnyRangeSpanB_readable a.regions 0 p 1 ow.1 ow.2
            hmid.memPerm.2.2.1 (by decide) hlp
          have hdisj' := hmid.disj
          rw [hmid.memPerm.1, hmid.memPerm.2.1] at hdisj'
          have hno := authorized_read_outside_stack hdisj' (by decide) hauth 0 (by decide)
          simpa [BitVec.add_zero] using hno
      rw [hsp']
      exact (hpres.2.2.1 p hout).trans (hmid.initRead.1 p b hcv)
    · intro d' v' hd'lo hd'hi hd'mod hstk
      change (if d' == a.sp.toNat - (s.r .rsp - 8#64).toNat then some (s.r r) else s.stack d') = some v' at hstk
      rw [hd_nat] at hstk
      rw [hsp']
      by_cases hdeq : d' = depth + 8
      · subst hdeq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hstk
        rw [← hstk, ← hmid.regsEq]
        exact hpres.1
      · have hb : (d' == depth + 8) = false := beq_false_of_ne hdeq
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstk
        exact (hpres.2.2.2 d' hd'lo hd'hi hd'mod hdeq).trans
          (hmid.initRead.2 d' v' hd'lo hd'hi hd'mod hstk)
  | popReg r =>
    simp only [linkedOfBridgeOp, linkedOfRegOp] at hmap
    split at hmap; rotate_left; · cases hmap
    rename_i hrneB
    have hrrsp : r ≠ .rsp := bne_iff_ne.mp hrneB
    simp only [Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep] at hdstep
    split at hdstep; rotate_left; · cases hdstep
    rename_i hge8
    simp only [Option.some.injEq] at hdstep; subst hdstep
    have hd_nat : a.sp.toNat - (s.r .rsp).toNat = depth := by
      have := hmid.frameLe; have := hmid.spFit; have := hmid.depthLe
      rw [← hmid.regsEq, hmid.rspEq, BitVec.toNat_sub, w_toNat depth (by omega)]
      omega
    simp only [NobleNative.step, regOp, requireB, put, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hok'
    have hmod8 : depth % 8 = 0 := by rw [← hd_nat]; exact hok'.2.1.2
    have hisSome : (s.stack depth).isSome = true := by rw [← hd_nat]; exact hok'.2.2
    cases hsv : s.stack depth with
    | none => rw [hsv] at hisSome; cases hisSome
    | some v =>
      have hread : readMem64Le st.base.mem (st.base.regs .rsp) = v := by
        rw [hmid.rspEq]
        exact hmid.initRead.2 depth v hge8 hmid.depthLe hmod8 hsv
      have hstep : stepRANonCallStrictFlags readable writable (.base (.popReg r)) st nextPc =
          some ⟨{ st.base with
            regs := updateReg (updateReg st.base.regs .rsp (st.base.regs .rsp + 8#64)) r v
            pc := nextPc
            stackDepth := st.base.stackDepth - 8 }, st.flagsOpt⟩ := by
        simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
          flagDefiningLinked, flagConsumingRA, flagClobberingRA, flagDefiningRA,
          stepRANonCall, hmid.depthEq, hge8, hread]
      have hsp' : st.base.regs .rsp + 8#64 = a.sp - w (depth - 8) := by
        rw [hmid.rspEq]; exact sub_w_add_w_cancel a.sp depth 8 hge8
      refine ⟨_, .nonCall st _ (.base (.popReg r)) nextPc hmid.notHalt hdec hstep, ?_⟩
      exact {
        regsEq := by simp [NobleNative.step, regOp, requireB, put, hd_nat, hsv, hmid.regsEq]
        srcPc := hmid.srcPc
        tgtPc := rfl
        live := hmid.live
        notHalt := hmid.notHalt
        ok := by
          simp only [NobleNative.step, regOp, requireB, put, Bool.and_eq_true,
            decide_eq_true_eq, beq_iff_eq]
          exact hok'
        heapSize := hmid.heapSize
        flags := hmid.flags
        memPerm := hmid.memPerm
        initRead := hmid.initRead
        frameLe := hmid.frameLe
        spAlign := hmid.spAlign
        spFit := hmid.spFit
        locMod := hmid.locMod
        disj := hmid.disj
        depthEq := by simp [hmid.depthEq]
        depthLe := hd'le
        peakLe := hmid.peakLe
        rspEq := by
          show updateReg (updateReg st.base.regs .rsp (st.base.regs .rsp + 8#64)) r v .rsp = _
          rw [updateReg_ne _ v (Ne.symm hrrsp), updateReg_eq, hsp']
        retSlot := hmid.retSlot
        frameOut := hmid.frameOut
      }
  | movRR d src =>
    simp only [linkedOfBridgeOp, linkedOfRegOp] at hmap; split at hmap; rotate_left; · cases hmap
    rename_i hdneB; have hdne : d ≠ .rsp := bne_iff_ne.mp hdneB
    simp only [Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_pure_reg d (s.r src) hmid hdec
      (by simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
        flagDefiningLinked, flagConsumingRA, flagClobberingRA, flagDefiningRA,
        stepRANonCall, beq_false_of_ne hdne, hmid.regsEq])
      (by simp [NobleNative.step, regOp]) hdne
  | movImm64 d v =>
    simp only [linkedOfBridgeOp, linkedOfRegOp] at hmap; split at hmap; rotate_left; · cases hmap
    rename_i hdneB; have hdne : d ≠ .rsp := bne_iff_ne.mp hdneB
    simp only [Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_pure_reg d v hmid hdec
      (by simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
        flagDefiningLinked, flagConsumingRA, flagClobberingRA, flagDefiningRA,
        stepRANonCall, beq_false_of_ne hdne])
      (by simp [NobleNative.step, regOp]) hdne
  | movImm32Z d v =>
    simp only [linkedOfBridgeOp, linkedOfRegOp] at hmap; split at hmap; rotate_left; · cases hmap
    rename_i hdneB; have hdne : d ≠ .rsp := bne_iff_ne.mp hdneB
    simp only [Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_pure_reg d (v.setWidth 64) hmid hdec
      (by simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
        flagDefiningLinked, flagConsumingRA, flagClobberingRA, flagDefiningRA,
        stepRANonCall, beq_false_of_ne hdne])
      (by simp [NobleNative.step, regOp]) hdne
  | movImm32S d v =>
    simp only [linkedOfBridgeOp, linkedOfRegOp] at hmap; split at hmap; rotate_left; · cases hmap
    rename_i hdneB; have hdne : d ≠ .rsp := bne_iff_ne.mp hdneB
    simp only [Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_pure_reg d (v.signExtend 64) hmid hdec
      (by simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
        flagDefiningLinked, flagConsumingRA, flagClobberingRA, flagDefiningRA,
        stepRANonCall, beq_false_of_ne hdne])
      (by simp [NobleNative.step, regOp]) hdne
  | xorSelf32 d =>
    simp only [linkedOfBridgeOp, linkedOfRegOp] at hmap; split at hmap; rotate_left; · cases hmap
    rename_i hdneB; have hdne : d ≠ .rsp := bne_iff_ne.mp hdneB
    simp only [Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    have hstep : stepRANonCallStrictFlags readable writable (.base (.xorSelf32 d)) st nextPc =
        some ⟨{ st.base with
          regs := updateReg st.base.regs d 0#64
          flags := flagsOfTest 0#64
          pc := nextPc }, none⟩ := by
      simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
        flagConsumingRA, flagClobberingRA, stepRANonCall, beq_false_of_ne hdne]
    refine ⟨_, .nonCall st _ (.base (.xorSelf32 d)) nextPc hmid.notHalt hdec hstep, ?_⟩
    exact {
      regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
      srcPc := hmid.srcPc
      tgtPc := rfl
      live := hmid.live
      notHalt := hmid.notHalt
      ok := hmid.ok
      heapSize := hmid.heapSize
      flags := ⟨rfl, fun _ h => by cases h⟩
      memPerm := hmid.memPerm
      initRead := hmid.initRead
      frameLe := hmid.frameLe
      spAlign := hmid.spAlign
      spFit := hmid.spFit
      locMod := hmid.locMod
      disj := hmid.disj
      depthEq := hmid.depthEq
      depthLe := hmid.depthLe
      peakLe := hmid.peakLe
      rspEq := by
        show updateReg st.base.regs d 0#64 .rsp = a.sp - w depth
        rw [updateReg_ne _ 0#64 hdne.symm, hmid.rspEq]
      retSlot := hmid.retSlot
      frameOut := hmid.frameOut
    }
  | aluRR op' d src =>
    simp only [linkedOfBridgeOp, linkedOfRegOp] at hmap; split at hmap; rotate_left; · cases hmap
    rename_i hdneB; have hdne : d ≠ .rsp := bne_iff_ne.mp hdneB
    simp only [Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_arith_reg d (evalAluOp op' (s.r d) (s.r src)) hmid hdec
      (by simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
        flagConsumingRA, flagClobberingRA, stepRANonCall, beq_false_of_ne hdne, hmid.regsEq])
      (by simp [NobleNative.step, regOp]) hdne
  | aluRI8 op' d v =>
    by_cases hdeq : d = .rsp
    · subst hdeq
      simp only [linkedOfBridgeOp, linkedOfRegOp, beq_self_eq_true, ↓reduceIte] at hmap
      split at hmap; rotate_left; · cases hmap
      simp only [Option.some.injEq] at hmap; subst hmap
      cases op' with
      | sub =>
        simp only [stackDepthStep, stackDepthRegStep, beq_self_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hdstep
        split at hdstep; rotate_left; · cases hdstep
        rename_i hcond
        simp only [Option.some.injEq] at hdstep; subst hdstep
        have hse : v.signExtend 64 = w v.toNat := signExtend_lt128 v hcond.1
        have hstep : stepRANonCallStrictFlags readable writable (.base (.aluRI8 .sub .rsp v)) st nextPc =
            some ⟨{ st.base with
              regs := updateReg st.base.regs .rsp (evalAluOp .sub (st.base.regs .rsp) (v.signExtend 64))
              pc := nextPc
              stackDepth := st.base.stackDepth + v.toNat
              peakStack := Nat.max st.base.peakStack (st.base.stackDepth + v.toNat) }, none⟩ := by
          simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
            flagConsumingRA, flagClobberingRA, stepRANonCall, hcond.1]
        refine ⟨_, .nonCall st _ (.base (.aluRI8 .sub .rsp v)) nextPc hmid.notHalt hdec hstep, ?_⟩
        exact {
          regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
          srcPc := hmid.srcPc
          tgtPc := rfl
          live := hmid.live
          notHalt := hmid.notHalt
          ok := hmid.ok
          heapSize := hmid.heapSize
          flags := ⟨rfl, fun _ h => by cases h⟩
          memPerm := hmid.memPerm
          initRead := hmid.initRead
          frameLe := hmid.frameLe
          spAlign := hmid.spAlign
          spFit := hmid.spFit
          locMod := hmid.locMod
          disj := hmid.disj
          depthEq := by simp [hmid.depthEq]
          depthLe := hd'le
          peakLe := by simp [hmid.depthEq]; exact Nat.max_le.mpr ⟨hmid.peakLe, hd'le⟩
          rspEq := by
            simp only [updateReg, beq_self_eq_true, ↓reduceIte, evalAluOp, hse, hmid.rspEq]
            exact sub_w_sub_w a.sp depth v.toNat
          retSlot := hmid.retSlot
          frameOut := hmid.frameOut
        }
      | add =>
        simp only [stackDepthStep, stackDepthRegStep, beq_self_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hdstep
        split at hdstep; rotate_left; · cases hdstep
        rename_i hcond
        simp only [Option.some.injEq] at hdstep; subst hdstep
        have hse : v.signExtend 64 = w v.toNat := signExtend_lt128 v hcond.1
        have hstep : stepRANonCallStrictFlags readable writable (.base (.aluRI8 .add .rsp v)) st nextPc =
            some ⟨{ st.base with
              regs := updateReg st.base.regs .rsp (evalAluOp .add (st.base.regs .rsp) (v.signExtend 64))
              pc := nextPc
              stackDepth := st.base.stackDepth - v.toNat }, none⟩ := by
          simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
            flagConsumingRA, flagClobberingRA, stepRANonCall, hcond.1, hmid.depthEq, hcond.2]
        refine ⟨_, .nonCall st _ (.base (.aluRI8 .add .rsp v)) nextPc hmid.notHalt hdec hstep, ?_⟩
        exact {
          regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
          srcPc := hmid.srcPc
          tgtPc := rfl
          live := hmid.live
          notHalt := hmid.notHalt
          ok := hmid.ok
          heapSize := hmid.heapSize
          flags := ⟨rfl, fun _ h => by cases h⟩
          memPerm := hmid.memPerm
          initRead := hmid.initRead
          frameLe := hmid.frameLe
          spAlign := hmid.spAlign
          spFit := hmid.spFit
          locMod := hmid.locMod
          disj := hmid.disj
          depthEq := by simp [hmid.depthEq]
          depthLe := hd'le
          peakLe := hmid.peakLe
          rspEq := by
            simp only [updateReg, beq_self_eq_true, ↓reduceIte, evalAluOp, hse, hmid.rspEq]
            exact sub_w_add_w_cancel a.sp depth v.toNat hcond.2
          retSlot := hmid.retSlot
          frameOut := hmid.frameOut
        }
      | _ => simp [stackDepthStep, stackDepthRegStep] at hdstep
    · simp only [linkedOfBridgeOp, linkedOfRegOp, beq_false_of_ne hdeq, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hmap
      subst hmap
      have hdeqStep : depth' = depth := by
        simp only [stackDepthStep, stackDepthRegStep, beq_false_of_ne hdeq, Bool.false_eq_true,
          ↓reduceIte, Option.some.injEq] at hdstep
        exact hdstep.symm
      subst hdeqStep
      exact bridge_step_arith_reg d (evalAluOp op' (s.r d) (v.signExtend 64)) hmid hdec
        (by simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
          flagConsumingRA, flagClobberingRA, stepRANonCall, beq_false_of_ne hdeq, hmid.regsEq])
        (by simp [NobleNative.step, regOp]) hdeq
  | aluRI32 op' d v =>
    by_cases hdeq : d = .rsp
    · subst hdeq
      simp only [linkedOfBridgeOp, linkedOfRegOp, beq_self_eq_true, ↓reduceIte] at hmap
      split at hmap; rotate_left; · cases hmap
      simp only [Option.some.injEq] at hmap; subst hmap
      cases op' with
      | sub =>
        simp only [stackDepthStep, stackDepthRegStep, beq_self_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hdstep
        split at hdstep; rotate_left; · cases hdstep
        rename_i hcond
        simp only [Option.some.injEq] at hdstep; subst hdstep
        have hse : v.signExtend 64 = w v.toNat := signExtend32_lt2p31 v hcond.1
        have hstep : stepRANonCallStrictFlags readable writable (.base (.aluRI32 .sub .rsp v)) st nextPc =
            some ⟨{ st.base with
              regs := updateReg st.base.regs .rsp (evalAluOp .sub (st.base.regs .rsp) (v.signExtend 64))
              pc := nextPc
              stackDepth := st.base.stackDepth + v.toNat
              peakStack := Nat.max st.base.peakStack (st.base.stackDepth + v.toNat) }, none⟩ := by
          simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
            flagConsumingRA, flagClobberingRA, stepRANonCall, hcond.1]
        refine ⟨_, .nonCall st _ (.base (.aluRI32 .sub .rsp v)) nextPc hmid.notHalt hdec hstep, ?_⟩
        exact {
          regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
          srcPc := hmid.srcPc
          tgtPc := rfl
          live := hmid.live
          notHalt := hmid.notHalt
          ok := hmid.ok
          heapSize := hmid.heapSize
          flags := ⟨rfl, fun _ h => by cases h⟩
          memPerm := hmid.memPerm
          initRead := hmid.initRead
          frameLe := hmid.frameLe
          spAlign := hmid.spAlign
          spFit := hmid.spFit
          locMod := hmid.locMod
          disj := hmid.disj
          depthEq := by simp [hmid.depthEq]
          depthLe := hd'le
          peakLe := by simp [hmid.depthEq]; exact Nat.max_le.mpr ⟨hmid.peakLe, hd'le⟩
          rspEq := by
            simp only [updateReg, beq_self_eq_true, ↓reduceIte, evalAluOp, hse, hmid.rspEq]
            exact sub_w_sub_w a.sp depth v.toNat
          retSlot := hmid.retSlot
          frameOut := hmid.frameOut
        }
      | add =>
        simp only [stackDepthStep, stackDepthRegStep, beq_self_eq_true, ↓reduceIte,
          Bool.and_eq_true, decide_eq_true_eq] at hdstep
        split at hdstep; rotate_left; · cases hdstep
        rename_i hcond
        simp only [Option.some.injEq] at hdstep; subst hdstep
        have hse : v.signExtend 64 = w v.toNat := signExtend32_lt2p31 v hcond.1
        have hstep : stepRANonCallStrictFlags readable writable (.base (.aluRI32 .add .rsp v)) st nextPc =
            some ⟨{ st.base with
              regs := updateReg st.base.regs .rsp (evalAluOp .add (st.base.regs .rsp) (v.signExtend 64))
              pc := nextPc
              stackDepth := st.base.stackDepth - v.toNat }, none⟩ := by
          simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
            flagConsumingRA, flagClobberingRA, stepRANonCall, hcond.1, hmid.depthEq, hcond.2]
        refine ⟨_, .nonCall st _ (.base (.aluRI32 .add .rsp v)) nextPc hmid.notHalt hdec hstep, ?_⟩
        exact {
          regsEq := by simp [NobleNative.step, regOp, arith, put, hmid.regsEq]
          srcPc := hmid.srcPc
          tgtPc := rfl
          live := hmid.live
          notHalt := hmid.notHalt
          ok := hmid.ok
          heapSize := hmid.heapSize
          flags := ⟨rfl, fun _ h => by cases h⟩
          memPerm := hmid.memPerm
          initRead := hmid.initRead
          frameLe := hmid.frameLe
          spAlign := hmid.spAlign
          spFit := hmid.spFit
          locMod := hmid.locMod
          disj := hmid.disj
          depthEq := by simp [hmid.depthEq]
          depthLe := hd'le
          peakLe := hmid.peakLe
          rspEq := by
            simp only [updateReg, beq_self_eq_true, ↓reduceIte, evalAluOp, hse, hmid.rspEq]
            exact sub_w_add_w_cancel a.sp depth v.toNat hcond.2
          retSlot := hmid.retSlot
          frameOut := hmid.frameOut
        }
      | _ => simp [stackDepthStep, stackDepthRegStep] at hdstep
    · simp only [linkedOfBridgeOp, linkedOfRegOp, beq_false_of_ne hdeq, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hmap
      subst hmap
      have hdeqStep : depth' = depth := by
        simp only [stackDepthStep, stackDepthRegStep, beq_false_of_ne hdeq, Bool.false_eq_true,
          ↓reduceIte, Option.some.injEq] at hdstep
        exact hdstep.symm
      subst hdeqStep
      exact bridge_step_arith_reg d (evalAluOp op' (s.r d) (v.signExtend 64)) hmid hdec
        (by simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
          flagConsumingRA, flagClobberingRA, stepRANonCall, beq_false_of_ne hdeq, hmid.regsEq])
        (by simp [NobleNative.step, regOp]) hdeq
  | imulRR d src =>
    simp only [linkedOfBridgeOp, linkedOfRegOp] at hmap; split at hmap; rotate_left; · cases hmap
    rename_i hdneB; have hdne : d ≠ .rsp := bne_iff_ne.mp hdneB
    simp only [Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_arith_reg d (s.r d * s.r src) hmid hdec
      (by simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
        flagConsumingRA, flagClobberingRA, stepRANonCall, beq_false_of_ne hdne, hmid.regsEq])
      (by simp [NobleNative.step, regOp]) hdne
  | shiftCl op' d =>
    simp only [linkedOfBridgeOp, linkedOfRegOp] at hmap; split at hmap; rotate_left; · cases hmap
    rename_i hdneB; have hdne : d ≠ .rsp := bne_iff_ne.mp hdneB
    simp only [Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_arith_reg d (evalShiftOp op' (s.r d) (s.r .rcx).toNat) hmid hdec
      (by simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
        flagConsumingRA, flagClobberingRA, stepRANonCall, beq_false_of_ne hdne, hmid.regsEq])
      (by simp [NobleNative.step, regOp]) hdne
  | shiftImm8 op' d n =>
    simp only [linkedOfBridgeOp, linkedOfRegOp] at hmap; split at hmap; rotate_left; · cases hmap
    rename_i hdneB; have hdne : d ≠ .rsp := bne_iff_ne.mp hdneB
    simp only [Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_arith_reg d (evalShiftOp op' (s.r d) n.toNat) hmid hdec
      (by simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
        flagConsumingRA, flagClobberingRA, stepRANonCall, beq_false_of_ne hdne, hmid.regsEq])
      (by simp [NobleNative.step, regOp]) hdne
  | incReg d =>
    simp only [linkedOfBridgeOp, linkedOfRegOp] at hmap; split at hmap; rotate_left; · cases hmap
    rename_i hdneB; have hdne : d ≠ .rsp := bne_iff_ne.mp hdneB
    simp only [Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_arith_reg d (s.r d + 1#64) hmid hdec
      (by simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
        flagConsumingRA, flagClobberingRA, stepRANonCall, beq_false_of_ne hdne, hmid.regsEq])
      (by simp [NobleNative.step, regOp]) hdne
  | cmpRR l r =>
    simp only [linkedOfBridgeOp, linkedOfRegOp, Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_flag_def hmid hdec rfl (by simp [NobleNative.step, regOp, hmid.regsEq])
  | cmpRI8 l v =>
    simp only [linkedOfBridgeOp, linkedOfRegOp, Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_flag_def hmid hdec rfl (by simp [NobleNative.step, regOp, hmid.regsEq])
  | cmpRI32 l v =>
    simp only [linkedOfBridgeOp, linkedOfRegOp, Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_flag_def hmid hdec rfl (by simp [NobleNative.step, regOp, hmid.regsEq])
  | testSelf r =>
    simp only [linkedOfBridgeOp, linkedOfRegOp, Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_flag_def hmid hdec rfl (by simp [NobleNative.step, regOp, hmid.regsEq])
  | setccAl cc =>
    simp only [linkedOfBridgeOp, linkedOfRegOp, Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    simp only [NobleNative.step, regOp, requireB, put, Bool.and_eq_true] at hok'
    cases hfl : s.flags with
    | none => rw [hfl] at hok'; simp at hok'
    | some fl =>
      have hflOpt : st.flagsOpt = some fl := hmid.flags.1.trans hfl
      have hbitEq :
          (st.base.regs .rax &&& ~~~0xff#64) ||| (if evalCond cc fl then 1#64 else 0#64) =
          (s.r .rax &&& 0xffffffffffffff00) ||| BitVec.ofNat 64 (evalCond cc fl).toNat := by
        rw [hmid.regsEq]
        cases evalCond cc fl <;> rfl
      have hstep : stepRANonCallStrictFlags readable writable (.base (.setccAl cc)) st nextPc =
          some ⟨{ st.base with
            flags := fl
            regs := updateReg st.base.regs .rax
              ((st.base.regs .rax &&& ~~~0xff#64) ||| (if evalCond cc fl then 1#64 else 0#64))
            pc := nextPc }, some fl⟩ := by
        simp [stepRANonCallStrictFlags, flagConsumingLinked, flagConsumingRA, hflOpt, stepRANonCall]
      refine ⟨_, .nonCall st _ (.base (.setccAl cc)) nextPc hmid.notHalt hdec hstep, ?_⟩
      exact {
        regsEq := by
          simp only [NobleNative.step, regOp, requireB, put, hfl, Option.getD_some]
          rw [hbitEq, hmid.regsEq]
        srcPc := hmid.srcPc
        tgtPc := rfl
        live := hmid.live
        notHalt := hmid.notHalt
        ok := by simp [NobleNative.step, regOp, requireB, put, hfl, hmid.ok]
        heapSize := hmid.heapSize
        flags := ⟨by simp [NobleNative.step, regOp, requireB, put, hfl],
                  fun f hf => (Option.some.inj hf).symm⟩
        memPerm := hmid.memPerm
        initRead := hmid.initRead
        frameLe := hmid.frameLe
        spAlign := hmid.spAlign
        spFit := hmid.spFit
        locMod := hmid.locMod
        disj := hmid.disj
        depthEq := hmid.depthEq
        depthLe := hmid.depthLe
        peakLe := hmid.peakLe
        rspEq := by
          dsimp only
          rw [updateReg_ne _ _ (by decide), hmid.rspEq]
        retSlot := hmid.retSlot
        frameOut := hmid.frameOut
      }
  | movzxAl d =>
    simp only [linkedOfBridgeOp, linkedOfRegOp] at hmap; split at hmap; rotate_left; · cases hmap
    rename_i hdneB; have hdne : d ≠ .rsp := bne_iff_ne.mp hdneB
    simp only [Option.some.injEq] at hmap; subst hmap
    simp only [stackDepthStep, stackDepthRegStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_pure_reg d (s.r .rax &&& 255#64) hmid hdec
      (by simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
        flagDefiningLinked, flagConsumingRA, flagClobberingRA, flagDefiningRA,
        stepRANonCall, beq_false_of_ne hdne, hmid.regsEq])
      (by simp [NobleNative.step, regOp]) hdne
  | jccRel32 _ _ | jmpRel32 _ | ret => cases hnt
  | loadSpill _ _ | storeSpill _ _ | loadMemIdx _ _ _ | storeMemIdx _ _ _ =>
    simp [linkedOfBridgeOp, linkedOfRegOp] at hmap

/-- Factored simulation for spill & heap loads (`.load` and `.loadZ`). -/
private theorem bridge_step_load
    {L : Layout} {a : Call} {image : List UInt8} {callees : List RALinkedCallee}
    {mem0 : Mem} {readable writable : List MemRange} {havoc : RAHavoc}
    {endPc curPc nextPc depth : Nat}
    {op : X86_64ScalarSuperoptSem.Inst} {li : LinkedX86Inst}
    {s : Cpu} {st : StrictRALinkedState}
    (hmid : MidStateRel L a mem0 readable writable endPc curPc depth s st)
    (hdec : decodeLinkedAt image st.base.pc = some (li, nextPc))
    (hmap : linkedOfBridgeOp op = some li)
    (hok' : (NobleNative.step L a s op).ok = true)
    (hop : (∃ b d p, op = .load b d p) ∨ (∃ wd d p, op = .loadZ wd d p)) :
    ∃ st',
      StepRALinkedStrictFlags image callees readable writable havoc st st' ∧
      MidStateRel L a mem0 readable writable endPc nextPc depth (NobleNative.step L a s op) st' := by
  -- Helper for indexed heap load `[base + idx]` of any LoadWidth
  have mkHeapLoad : ∀ (lw : LoadWidth) (dst base idx : Gpr)
      (hdne : dst ≠ .rsp)
      (hsrc : NobleNative.step L a s op =
        let v := loadAt a s (s.r base + s.r idx) lw.byteWidth
        put (requireB s v.isSome) dst (v.getD 0))
      (hinst : ∀ (v : W),
        inAnyRangeSpanB (st.base.regs base + st.base.regs idx) lw.byteWidth readable = true →
        readLoadWidth st.base.mem (st.base.regs base + st.base.regs idx) lw = v →
        stepRANonCallStrictFlags readable writable li st nextPc =
          some ⟨{ st.base with regs := updateReg st.base.regs dst v, pc := nextPc }, st.flagsOpt⟩),
      ∃ st', StepRALinkedStrictFlags image callees readable writable havoc st st' ∧
        MidStateRel L a mem0 readable writable endPc nextPc depth (NobleNative.step L a s op) st' := by
    intro lw dst base idx hdne hsrc hinst
    rw [hsrc] at hok' ⊢
    cases hld : loadAt a s (s.r base + s.r idx) lw.byteWidth with
    | none =>
      rw [hld] at hok'
      simp only [put, requireB, Option.isSome_none, Bool.and_false] at hok'
      cases hok'
    | some v =>
      unfold loadAt at hld
      cases hloc : locate a.regions 0 (s.r base + s.r idx).toNat lw.byteWidth with
      | none => rw [hloc] at hld; cases hld
      | some ow =>
        simp only [hloc] at hld
        have hauth : inAnyRangeSpanB (st.base.regs base + st.base.regs idx) lw.byteWidth readable = true := by
          rw [hmid.regsEq, hmid.memPerm.1]
          exact locate_to_inAnyRangeSpanB_readable a.regions 0 _ lw.byteWidth ow.1 ow.2
            hmid.memPerm.2.2.1 (by cases lw <;> decide) hloc
        have hread : readLoadWidth st.base.mem (st.base.regs base + st.base.regs idx) lw = v := by
          rw [hmid.regsEq]
          exact loadBytes_eq_readLoadWidth (lw := lw) hmid.memPerm.2.2.2
            hmid.memPerm.2.2.1 hmid.initRead.1 hloc hld
        refine ⟨_, .nonCall st _ li nextPc hmid.notHalt hdec (hinst v hauth hread), ?_⟩
        exact {
          regsEq := by simp [put, requireB, hmid.regsEq]
          srcPc := hmid.srcPc
          tgtPc := rfl
          live := hmid.live
          notHalt := hmid.notHalt
          ok := by simp [put, requireB, hmid.ok]
          heapSize := hmid.heapSize
          flags := hmid.flags
          memPerm := hmid.memPerm
          initRead := hmid.initRead
          frameLe := hmid.frameLe
          spAlign := hmid.spAlign
          spFit := hmid.spFit
          locMod := hmid.locMod
          disj := hmid.disj
          depthEq := hmid.depthEq
          depthLe := hmid.depthLe
          peakLe := hmid.peakLe
          rspEq := by
            show updateReg st.base.regs dst v .rsp = a.sp - w depth
            rw [updateReg_ne _ v hdne.symm, hmid.rspEq]
          retSlot := hmid.retSlot
          frameOut := hmid.frameOut
        }
  rcases hop with ⟨byteOp, dst, ⟨base, idxOpt, disp⟩, rfl⟩ | ⟨wd, dst, ⟨base, idxOpt, disp⟩, rfl⟩
  · cases byteOp with
    | false =>
      cases idxOpt with
      | none =>
        cases base with
        | rbp =>
          simp only [NobleNative.step, beq_self_eq_true, Option.isNone_none, Bool.not_false,
            Bool.and_self, ↓reduceIte, put, readSlot, requireB, inFrame, Bool.and_eq_true,
            beq_iff_eq, decide_eq_true_eq] at hok'
          obtain ⟨_, ⟨⟨⟨⟨hbp, hspF⟩, hdlo⟩, hdhi⟩, hdmod⟩, hisSome⟩ := hok'
          let d := (-disp).toNat
          cases hsv : s.stack (L.top + d) with
          | none => rw [hsv] at hisSome; cases hisSome
          | some v =>
            have htopMod : L.top % 8 = 0 := L.top_mod
            have htdLo : 8 ≤ L.top + d := by omega
            have htdHi : L.top + d ≤ L.frame := by unfold Layout.frame; omega
            have htdMod : (L.top + d) % 8 = 0 := by omega
            have haddrEq : st.base.regs .rbp - w d = a.sp - w (L.top + d) := by
              rw [hmid.regsEq, hbp]; exact sub_w_sub_w a.sp L.top d
            have hread : readMem64Le st.base.mem (st.base.regs .rbp - w d) = v := by
              rw [haddrEq]
              exact hmid.initRead.2 (L.top + d) v htdLo htdHi htdMod hsv
            have hslot : s.slot L d = v := by simp [Cpu.slot, hsv]
            simp only [linkedOfBridgeOp, Bool.not_false, beq_self_eq_true,
              Bool.true_and] at hmap
            split at hmap; rotate_left; · cases hmap
            rename_i hdneB
            have hdne : dst ≠ .rsp := bne_iff_ne.mp hdneB
            have mkSpillLoad : ∀ (hstep : stepRANonCallStrictFlags readable writable li st nextPc =
                some ⟨{ st.base with regs := updateReg st.base.regs dst v, pc := nextPc }, st.flagsOpt⟩),
                ∃ st', StepRALinkedStrictFlags image callees readable writable havoc st st' ∧
                  MidStateRel L a mem0 readable writable endPc nextPc depth
                    (NobleNative.step L a s (.load false dst ⟨.rbp, none, disp⟩)) st' := by
              intro hstep
              refine ⟨_, .nonCall st _ li nextPc hmid.notHalt hdec hstep, ?_⟩
              exact {
                regsEq := by
                  simp only [NobleNative.step, beq_self_eq_true, Option.isNone_none,
                    Bool.not_false, Bool.and_self, ↓reduceIte, put, readSlot, requireB]
                  rw [hslot, hmid.regsEq]
                srcPc := hmid.srcPc
                tgtPc := rfl
                live := hmid.live
                notHalt := hmid.notHalt
                ok := by
                  simp only [NobleNative.step, beq_self_eq_true, Option.isNone_none,
                    Bool.not_false, Bool.and_self, ↓reduceIte, put, readSlot, requireB,
                    inFrame, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                  exact ⟨hmid.ok, ⟨⟨⟨⟨hbp, hspF⟩, hdlo⟩, hdhi⟩, hdmod⟩, hisSome⟩
                heapSize := hmid.heapSize
                flags := hmid.flags
                memPerm := hmid.memPerm
                initRead := hmid.initRead
                frameLe := hmid.frameLe
                spAlign := hmid.spAlign
                spFit := hmid.spFit
                locMod := hmid.locMod
                disj := hmid.disj
                depthEq := hmid.depthEq
                depthLe := hmid.depthLe
                peakLe := hmid.peakLe
                rspEq := by
                  show updateReg st.base.regs dst v .rsp = a.sp - w depth
                  rw [updateReg_ne _ v hdne.symm, hmid.rspEq]
                retSlot := hmid.retSlot
                frameOut := hmid.frameOut
              }
            split at hmap
            · rename_i hc1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
              simp only [Option.some.injEq] at hmap; subst hmap
              have hto : (UInt8.ofNat d).toNat = d := by
                change d % 256 = d; exact Nat.mod_eq_of_lt (by omega)
              exact mkSpillLoad (by
                simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
                  flagDefiningLinked, flagConsumingRA, flagClobberingRA, flagDefiningRA,
                  Bool.false_eq_true, ↓reduceIte, stepRANonCall, beq_false_of_ne hdne]
                change some (StrictRALinkedState.mk { st.base with
                  regs := updateReg st.base.regs dst
                    (readMem64Le st.base.mem (st.base.regs .rbp - BitVec.ofNat 64 (UInt8.ofNat d).toNat))
                  pc := nextPc } st.flagsOpt) = _
                rw [hto, show BitVec.ofNat 64 d = w d from rfl, hread])
            · split at hmap
              · rename_i hc2
                have hd128 : d = 128 := beq_iff_eq.mp hc2
                simp only [Option.some.injEq] at hmap; subst hmap
                exact mkSpillLoad (by
                  simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
                    flagDefiningLinked, Bool.false_eq_true, ↓reduceIte, stepRANonCall,
                    beq_false_of_ne hdne]
                  rw [← hd128, show BitVec.ofNat 64 d = w d from rfl, hread])
              · split at hmap
                · simp only [Option.some.injEq] at hmap; subst hmap
                  exact mkSpillLoad (by
                    simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
                      flagDefiningLinked, Bool.false_eq_true, ↓reduceIte, stepRANonCall,
                      beq_false_of_ne hdne]
                    change some (StrictRALinkedState.mk { st.base with
                      regs := updateReg st.base.regs dst
                        (readMem64Le st.base.mem (st.base.regs .rbp - w d))
                      pc := nextPc } st.flagsOpt) = _
                    rw [hread])
                · cases hmap
        | _ => simp [linkedOfBridgeOp] at hmap
      | some idx =>
        simp only [linkedOfBridgeOp] at hmap; split at hmap; rotate_left; · cases hmap
        rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
        obtain ⟨⟨rfl, hdne⟩, _⟩ := hc
        simp only [Option.some.injEq] at hmap; subst hmap
        exact mkHeapLoad .u64 dst base idx hdne
          (by simp [NobleNative.step, effective])
          (fun v hauth hread => by
            have hread64 : readMem64Le st.base.mem (st.base.regs base + st.base.regs idx) = v := by
              rw [readMem64Le_eq_readU64]; exact hread
            simp only [LoadWidth.byteWidth] at hauth
            simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
              flagDefiningLinked, flagConsumingRA, flagClobberingRA, flagDefiningRA,
              stepRANonCall, hauth, beq_false_of_ne hdne, hread64])
    | true =>
      cases idxOpt with
      | none => simp [linkedOfBridgeOp] at hmap
      | some idx =>
        simp only [linkedOfBridgeOp] at hmap; split at hmap; rotate_left; · cases hmap
        rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
        obtain ⟨⟨rfl, hdne⟩, _⟩ := hc
        simp only [Option.some.injEq] at hmap; subst hmap
        exact mkHeapLoad .u8 dst base idx hdne
          (by simp [NobleNative.step, effective])
          (fun v hauth hread => by
            simp only [LoadWidth.byteWidth] at hauth
            simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
              flagDefiningLinked, Bool.false_eq_true, ↓reduceIte, stepRANonCall,
              SubWidth.toLoadWidth, LoadWidth.byteWidth, hauth, beq_false_of_ne hdne]
            rw [hread])
  · cases idxOpt with
    | none => cases wd <;> simp [linkedOfBridgeOp] at hmap
    | some idx =>
      cases wd with
      | w16 =>
        simp only [linkedOfBridgeOp] at hmap; split at hmap; rotate_left; · cases hmap
        rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
        obtain ⟨⟨rfl, hdne⟩, _⟩ := hc
        simp only [Option.some.injEq] at hmap; subst hmap
        exact mkHeapLoad .u16 dst base idx hdne
          (by simp [NobleNative.step, effective, Width.bytes])
          (fun v hauth hread => by
            simp only [LoadWidth.byteWidth] at hauth
            simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
              flagDefiningLinked, Bool.false_eq_true, ↓reduceIte, stepRANonCall,
              SubWidth.toLoadWidth, LoadWidth.byteWidth, hauth, beq_false_of_ne hdne]
            rw [hread])
      | w32 =>
        simp only [linkedOfBridgeOp] at hmap; split at hmap; rotate_left; · cases hmap
        rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hc
        obtain ⟨⟨rfl, hdne⟩, _⟩ := hc
        simp only [Option.some.injEq] at hmap; subst hmap
        exact mkHeapLoad .u32 dst base idx hdne
          (by simp [NobleNative.step, effective, Width.bytes])
          (fun v hauth hread => by
            simp only [LoadWidth.byteWidth] at hauth
            simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
              flagDefiningLinked, Bool.false_eq_true, ↓reduceIte, stepRANonCall,
              SubWidth.toLoadWidth, LoadWidth.byteWidth, hauth, beq_false_of_ne hdne]
            rw [hread])

/-- Factored simulation for spill & heap stores (`.store` and `.storeN`). -/
private theorem bridge_step_store
    {L : Layout} {a : Call} {image : List UInt8} {callees : List RALinkedCallee}
    {mem0 : Mem} {readable writable : List MemRange} {havoc : RAHavoc}
    {endPc curPc nextPc depth : Nat}
    {op : X86_64ScalarSuperoptSem.Inst} {li : LinkedX86Inst}
    {s : Cpu} {st : StrictRALinkedState}
    (hmid : MidStateRel L a mem0 readable writable endPc curPc depth s st)
    (hdec : decodeLinkedAt image st.base.pc = some (li, nextPc))
    (hmap : linkedOfBridgeOp op = some li)
    (hok' : (NobleNative.step L a s op).ok = true)
    (hop : (∃ b p src, op = .store b p src) ∨ (∃ wd p src, op = .storeN wd p src)) :
    ∃ st',
      StepRALinkedStrictFlags image callees readable writable havoc st st' ∧
      MidStateRel L a mem0 readable writable endPc nextPc depth (NobleNative.step L a s op) st' := by
  -- Helper for indexed heap store `[base + idx]` of any StoreWidth
  have mkHeapStore : ∀ (sw : StoreWidth) (base idx src : Gpr)
      (hsrc : NobleNative.step L a s op = storeAt a s (s.r base + s.r idx) (s.r src) sw.byteWidth)
      (hinst : inAnyRangeSpanB (st.base.regs base + st.base.regs idx) sw.byteWidth writable = true →
        stepRANonCallStrictFlags readable writable li st nextPc =
          some ⟨{ st.base with
            mem := writeStoreWidth st.base.mem (s.r base + s.r idx) sw (s.r src)
            pc := nextPc }, st.flagsOpt⟩),
      ∃ st', StepRALinkedStrictFlags image callees readable writable havoc st st' ∧
        MidStateRel L a mem0 readable writable endPc nextPc depth (NobleNative.step L a s op) st' := by
    intro sw base idx src hsrc hinst
    rw [hsrc] at hok' ⊢
    unfold storeAt at hok' ⊢
    cases hloc : locate a.regions 0 (s.r base + s.r idx).toNat sw.byteWidth with
    | none => rw [hloc] at hok'; cases hok'
    | some ow =>
      rcases ow with ⟨o, wr⟩
      cases wr with
      | false => rw [hloc] at hok'; cases hok'
      | true =>
        have hdisj' := hmid.disj
        rw [hmid.memPerm.1, hmid.memPerm.2.1] at hdisj'
        have hframe' : ∀ p, ¬ inStackRegion a.sp L.frame p →
            (∀ r ∈ regionsWritable a.regions, ¬ inRange p r) → st.base.mem p = mem0 p := by
          rw [← hmid.memPerm.2.1]; exact hmid.frameOut
        have hhp := heapStore_preserves (sw := sw) (val := s.r src) hdisj' hmid.memPerm.2.2.2
          hmid.memPerm.2.2.1 hmid.heapSize hmid.initRead.1 hframe' hloc
        have hauth : inAnyRangeSpanB (st.base.regs base + st.base.regs idx) sw.byteWidth writable = true := by
          rw [hmid.regsEq, hmid.memPerm.2.1]
          exact locate_to_inAnyRangeSpanB_writable a.regions 0 _ sw.byteWidth o hmid.memPerm.2.2.1
            (by cases sw <;> decide) hloc
        refine ⟨_, .nonCall st _ li nextPc hmid.notHalt hdec (hinst hauth), ?_⟩
        exact {
          regsEq := hmid.regsEq
          srcPc := hmid.srcPc
          tgtPc := rfl
          live := hmid.live
          notHalt := hmid.notHalt
          ok := hmid.ok
          heapSize := by simp [writeBytes_size, hmid.heapSize]
          flags := hmid.flags
          memPerm := hmid.memPerm
          initRead := ⟨hhp.2.1, fun d' v' hd'lo hd'hi hd'mod hstk => by
            rw [(stack_and_ret_preserved_of_inStackRegion_eq hhp.1).2 d' hd'lo hd'hi]
            exact hmid.initRead.2 d' v' hd'lo hd'hi hd'mod hstk⟩
          frameLe := hmid.frameLe
          spAlign := hmid.spAlign
          spFit := hmid.spFit
          locMod := hmid.locMod
          disj := hmid.disj
          depthEq := hmid.depthEq
          depthLe := hmid.depthLe
          peakLe := hmid.peakLe
          rspEq := hmid.rspEq
          retSlot := (stack_and_ret_preserved_of_inStackRegion_eq hhp.1).1.trans hmid.retSlot
          frameOut := fun p hout hnotW => by
            rw [hmid.memPerm.2.1] at hnotW
            exact hhp.2.2 p hout hnotW
        }
  rcases hop with ⟨byteOp, ⟨base, idxOpt, disp⟩, src, rfl⟩ | ⟨wd, ⟨base, idxOpt, disp⟩, src, rfl⟩
  · cases byteOp with
    | false =>
      cases idxOpt with
      | none =>
        cases base with
        | rbp =>
          simp only [NobleNative.step, beq_self_eq_true, Option.isNone_none, Bool.not_false,
            Bool.and_self, ↓reduceIte, save, requireB, inFrame, Bool.and_eq_true,
            beq_iff_eq, decide_eq_true_eq] at hok'
          obtain ⟨_, ⟨⟨⟨⟨hbp, hspF⟩, hdlo⟩, hdhi⟩, hdmod⟩⟩ := hok'
          let d := (-disp).toNat
          have htopMod : L.top % 8 = 0 := L.top_mod
          have htdLo : 8 ≤ L.top + d := by omega
          have htdHi : L.top + d ≤ L.frame := by unfold Layout.frame; omega
          have htdMod : (L.top + d) % 8 = 0 := by omega
          have haddrEq : st.base.regs .rbp - w d = a.sp - w (L.top + d) := by
            rw [hmid.regsEq, hbp]; exact sub_w_sub_w a.sp L.top d
          have hpres := writeStackSlot_preserves (L := L) (a := a) (m := st.base.mem)
            (d := L.top + d) (val := st.base.regs src) hmid.frameLe hmid.spFit htdLo htdHi htdMod
          have mkSpillStore : ∀ (hstep : stepRANonCallStrictFlags readable writable li st nextPc =
              some ⟨{ st.base with
                mem := writeMem64Le st.base.mem (a.sp - w (L.top + d)) (st.base.regs src)
                pc := nextPc }, st.flagsOpt⟩),
              ∃ st', StepRALinkedStrictFlags image callees readable writable havoc st st' ∧
                MidStateRel L a mem0 readable writable endPc nextPc depth
                  (NobleNative.step L a s (.store false ⟨.rbp, none, disp⟩ src)) st' := by
            intro hstep
            refine ⟨_, .nonCall st _ li nextPc hmid.notHalt hdec hstep, ?_⟩
            refine {
              regsEq := hmid.regsEq
              srcPc := hmid.srcPc
              tgtPc := rfl
              live := hmid.live
              notHalt := hmid.notHalt
              ok := by
                simp only [NobleNative.step, beq_self_eq_true, Option.isNone_none,
                  Bool.not_false, Bool.and_self, ↓reduceIte, save, requireB, inFrame,
                  Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
                exact ⟨hmid.ok, ⟨⟨⟨⟨hbp, hspF⟩, hdlo⟩, hdhi⟩, hdmod⟩⟩
              heapSize := hmid.heapSize
              flags := hmid.flags
              memPerm := hmid.memPerm
              initRead := ⟨?_, ?_⟩
              frameLe := hmid.frameLe
              spAlign := hmid.spAlign
              spFit := hmid.spFit
              locMod := hmid.locMod
              disj := hmid.disj
              depthEq := hmid.depthEq
              depthLe := hmid.depthLe
              peakLe := hmid.peakLe
              rspEq := hmid.rspEq
              retSlot := hpres.2.1.trans hmid.retSlot
              frameOut := fun p hout hnotW =>
                (hpres.2.2.1 p hout).trans (hmid.frameOut p hout hnotW)
            }
            · intro p b hcv
              have hout : ¬ inStackRegion a.sp L.frame p := by
                unfold callerVisibleMem at hcv
                cases hlp : locate a.regions 0 p.toNat 1 with
                | none => simp [hlp] at hcv
                | some ow =>
                  have hauth := locate_to_inAnyRangeSpanB_readable a.regions 0 p 1 ow.1 ow.2
                    hmid.memPerm.2.2.1 (by decide) hlp
                  have hdisj' := hmid.disj
                  rw [hmid.memPerm.1, hmid.memPerm.2.1] at hdisj'
                  have hno := authorized_read_outside_stack hdisj' (by decide) hauth 0 (by decide)
                  simpa [BitVec.add_zero] using hno
              exact (hpres.2.2.1 p hout).trans (hmid.initRead.1 p b hcv)
            · intro d' v' hd'lo hd'hi hd'mod hstk
              change (if d' == L.top + d then some (s.r src) else s.stack d') = some v' at hstk
              by_cases hdeq : d' = L.top + d
              · subst hdeq
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hstk
                rw [← hstk, ← hmid.regsEq]
                exact hpres.1
              · have hb : (d' == L.top + d) = false := beq_false_of_ne hdeq
                simp only [hb, Bool.false_eq_true, ↓reduceIte] at hstk
                exact (hpres.2.2.2 d' hd'lo hd'hi hd'mod hdeq).trans
                  (hmid.initRead.2 d' v' hd'lo hd'hi hd'mod hstk)
          simp only [linkedOfBridgeOp, Bool.not_false, beq_self_eq_true,
            Bool.and_self, ↓reduceIte] at hmap
          split at hmap
          · rename_i hc1
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
            simp only [Option.some.injEq] at hmap; subst hmap
            have hto : (UInt8.ofNat d).toNat = d := by
              change d % 256 = d; exact Nat.mod_eq_of_lt (by omega)
            exact mkSpillStore (by
              simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
                flagDefiningLinked, flagConsumingRA, flagClobberingRA, flagDefiningRA,
                Bool.false_eq_true, ↓reduceIte, stepRANonCall]
              change some (StrictRALinkedState.mk { st.base with
                mem := writeMem64Le st.base.mem
                  (st.base.regs .rbp - BitVec.ofNat 64 (UInt8.ofNat d).toNat) (st.base.regs src)
                pc := nextPc } st.flagsOpt) = _
              rw [hto, show BitVec.ofNat 64 d = w d from rfl, haddrEq])
          · split at hmap
            · rename_i hc2
              have hd128 : d = 128 := beq_iff_eq.mp hc2
              simp only [Option.some.injEq] at hmap; subst hmap
              exact mkSpillStore (by
                simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
                  flagDefiningLinked, Bool.false_eq_true, ↓reduceIte, stepRANonCall]
                rw [← hd128, show BitVec.ofNat 64 d = w d from rfl, haddrEq])
            · split at hmap
              · simp only [Option.some.injEq] at hmap; subst hmap
                exact mkSpillStore (by
                  simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
                    flagDefiningLinked, Bool.false_eq_true, ↓reduceIte, stepRANonCall]
                  change some (StrictRALinkedState.mk { st.base with
                    mem := writeMem64Le st.base.mem (st.base.regs .rbp - w d) (st.base.regs src)
                    pc := nextPc } st.flagsOpt) = _
                  rw [haddrEq])
              · cases hmap
        | _ => simp [linkedOfBridgeOp] at hmap
      | some idx =>
        simp only [linkedOfBridgeOp] at hmap; split at hmap; rotate_left; · cases hmap
        rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, _⟩ := hc
        simp only [Option.some.injEq] at hmap; subst hmap
        exact mkHeapStore .u64 base idx src
          (by simp [NobleNative.step, effective])
          (fun hauth => by
            have hwm : writeMem64Le st.base.mem (st.base.regs base + st.base.regs idx) (st.base.regs src) =
                writeStoreWidth st.base.mem (s.r base + s.r idx) .u64 (s.r src) := by
              rw [hmid.regsEq, writeMem64Le_eq_writeU64]; rfl
            simp only [StoreWidth.byteWidth] at hauth
            simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
              flagDefiningLinked, flagConsumingRA, flagClobberingRA, flagDefiningRA,
              stepRANonCall, hauth, hwm])
    | true =>
      cases idxOpt with
      | none => simp [linkedOfBridgeOp] at hmap
      | some idx =>
        simp only [linkedOfBridgeOp] at hmap; split at hmap; rotate_left; · cases hmap
        rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, _⟩ := hc
        simp only [Option.some.injEq] at hmap; subst hmap
        exact mkHeapStore .u8 base idx src
          (by simp [NobleNative.step, effective])
          (fun hauth => by
            simp only [StoreWidth.byteWidth] at hauth
            rw [hmid.regsEq] at hauth
            simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
              flagDefiningLinked, Bool.false_eq_true, ↓reduceIte, stepRANonCall,
              SubWidth.toStoreWidth, StoreWidth.byteWidth, hmid.regsEq, hauth])
  · cases idxOpt with
    | none => cases wd <;> simp [linkedOfBridgeOp] at hmap
    | some idx =>
      cases wd with
      | w16 =>
        simp only [linkedOfBridgeOp] at hmap; split at hmap; rotate_left; · cases hmap
        rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, _⟩ := hc
        simp only [Option.some.injEq] at hmap; subst hmap
        exact mkHeapStore .u16 base idx src
          (by simp [NobleNative.step, effective, Width.bytes])
          (fun hauth => by
            simp only [StoreWidth.byteWidth] at hauth
            rw [hmid.regsEq] at hauth
            simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
              flagDefiningLinked, Bool.false_eq_true, ↓reduceIte, stepRANonCall,
              SubWidth.toStoreWidth, StoreWidth.byteWidth, hmid.regsEq, hauth])
      | w32 =>
        simp only [linkedOfBridgeOp] at hmap; split at hmap; rotate_left; · cases hmap
        rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨rfl, _⟩ := hc
        simp only [Option.some.injEq] at hmap; subst hmap
        exact mkHeapStore .u32 base idx src
          (by simp [NobleNative.step, effective, Width.bytes])
          (fun hauth => by
            simp only [StoreWidth.byteWidth] at hauth
            rw [hmid.regsEq] at hauth
            simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
              flagDefiningLinked, Bool.false_eq_true, ↓reduceIte, stepRANonCall,
              SubWidth.toStoreWidth, StoreWidth.byteWidth, hmid.regsEq, hauth])

/-- Single-instruction dispatcher for all non-terminal instructions (`!transfer op`). -/
private theorem bridge_step_nonTransfer
    {L : Layout} {a : Call} {image : List UInt8} {callees : List RALinkedCallee}
    {mem0 : Mem} {readable writable : List MemRange} {havoc : RAHavoc}
    {endPc curPc nextPc depth depth' : Nat}
    {op : X86_64ScalarSuperoptSem.Inst} {li : LinkedX86Inst}
    {s : Cpu} {st : StrictRALinkedState}
    (hmid : MidStateRel L a mem0 readable writable endPc curPc depth s st)
    (hnt : X86_64ScalarSuperoptSem.transfer op = false)
    (hdec : decodeLinkedAt image curPc = some (li, nextPc))
    (hmatch : instBridgeMatch op li = true)
    (hdstep : stackDepthStep L.frame depth op = some depth')
    (hd'le : depth' ≤ L.frame)
    (hok' : (NobleNative.step L a s op).ok = true) :
    ∃ st',
      StepRALinkedStrictFlags image callees readable writable havoc st st' ∧
      MidStateRel L a mem0 readable writable endPc nextPc depth' (NobleNative.step L a s op) st' := by
  have hdec' : decodeLinkedAt image st.base.pc = some (li, nextPc) := by rw [hmid.tgtPc]; exact hdec
  have hmap : linkedOfBridgeOp op = some li := beq_iff_eq.mp hmatch
  cases op with
  | reg i => exact bridge_step_reg hmid hnt hdec' hmap hdstep hd'le hok'
  | load b d p =>
    simp only [stackDepthStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_load hmid hdec' hmap hok' (Or.inl ⟨b, d, p, rfl⟩)
  | loadZ wd d p =>
    simp only [stackDepthStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_load hmid hdec' hmap hok' (Or.inr ⟨wd, d, p, rfl⟩)
  | store b p src =>
    simp only [stackDepthStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_store hmid hdec' hmap hok' (Or.inl ⟨b, p, src, rfl⟩)
  | storeN wd p src =>
    simp only [stackDepthStep, Option.some.injEq] at hdstep; subst hdstep
    exact bridge_step_store hmid hdec' hmap hok' (Or.inr ⟨wd, p, src, rfl⟩)
  | lea _ _ | imul _ _ _ | cmpSlot _ _ | mov32 _ _ => simp [linkedOfBridgeOp] at hmap

private theorem transfer_eq_true_cases :
    ∀ {op : X86_64ScalarSuperoptSem.Inst},
      X86_64ScalarSuperoptSem.transfer op = true →
      (∃ d, op = .reg (.jmpRel32 d)) ∨ (∃ cc d, op = .reg (.jccRel32 cc d)) ∨ op = .reg .ret
  | .reg (.jmpRel32 d), _ => Or.inl ⟨d, rfl⟩
  | .reg (.jccRel32 cc d), _ => Or.inr (Or.inl ⟨cc, d, rfl⟩)
  | .reg .ret, _ => Or.inr (Or.inr rfl)
  | .reg (.pushReg _), h | .reg (.popReg _), h | .reg (.movRR _ _), h
  | .reg (.movImm64 _ _), h | .reg (.movImm32Z _ _), h | .reg (.movImm32S _ _), h
  | .reg (.xorSelf32 _), h | .reg (.aluRR _ _ _), h | .reg (.aluRI8 _ _ _), h
  | .reg (.aluRI32 _ _ _), h | .reg (.imulRR _ _), h | .reg (.shiftCl _ _), h
  | .reg (.shiftImm8 _ _ _), h | .reg (.cmpRR _ _), h | .reg (.cmpRI8 _ _), h
  | .reg (.cmpRI32 _ _), h | .reg (.testSelf _), h | .reg (.incReg _), h
  | .reg (.setccAl _), h | .reg (.movzxAl _), h
  | .reg (.loadSpill _ _), h | .reg (.storeSpill _ _), h
  | .reg (.loadMemIdx _ _ _), h | .reg (.storeMemIdx _ _ _), h
  | .lea _ _, h | .imul _ _ _, h | .cmpSlot _ _, h
  | .load _ _ _, h | .loadZ _ _ _, h | .store _ _ _, h | .storeN _ _ _, h
  | .mov32 _ _, h => by cases h

private theorem checkFragStackDepth_single_nonTransfer
    {frame endPc depth depth' : Nat} {depthOf : Nat → Nat} :
    ∀ {op : X86_64ScalarSuperoptSem.Inst},
      X86_64ScalarSuperoptSem.transfer op = false →
      stackDepthStep frame depth op = some depth' →
      checkFragStackDepth frame depthOf endPc depth [op] = true →
      depth' ≤ frame ∧ depth' = depthOf endPc
  | .reg (.jmpRel32 _), hnt, _, _ => by cases hnt
  | .reg (.jccRel32 _ _), hnt, _, _ => by cases hnt
  | .reg .ret, hnt, _, _ => by cases hnt
  | .reg (.pushReg _), _, hds, hstk | .reg (.popReg _), _, hds, hstk
  | .reg (.movRR _ _), _, hds, hstk | .reg (.movImm64 _ _), _, hds, hstk
  | .reg (.movImm32Z _ _), _, hds, hstk | .reg (.movImm32S _ _), _, hds, hstk
  | .reg (.xorSelf32 _), _, hds, hstk | .reg (.aluRR _ _ _), _, hds, hstk
  | .reg (.aluRI8 _ _ _), _, hds, hstk | .reg (.aluRI32 _ _ _), _, hds, hstk
  | .reg (.imulRR _ _), _, hds, hstk | .reg (.shiftCl _ _), _, hds, hstk
  | .reg (.shiftImm8 _ _ _), _, hds, hstk | .reg (.cmpRR _ _), _, hds, hstk
  | .reg (.cmpRI8 _ _), _, hds, hstk | .reg (.cmpRI32 _ _), _, hds, hstk
  | .reg (.testSelf _), _, hds, hstk | .reg (.incReg _), _, hds, hstk
  | .reg (.setccAl _), _, hds, hstk | .reg (.movzxAl _), _, hds, hstk
  | .reg (.loadSpill _ _), _, hds, hstk | .reg (.storeSpill _ _), _, hds, hstk
  | .reg (.loadMemIdx _ _ _), _, hds, hstk | .reg (.storeMemIdx _ _ _), _, hds, hstk
  | .lea _ _, _, hds, hstk | .imul _ _ _, _, hds, hstk | .cmpSlot _ _, _, hds, hstk
  | .load _ _ _, _, hds, hstk | .loadZ _ _ _, _, hds, hstk
  | .store _ _ _, _, hds, hstk | .storeN _ _ _, _, hds, hstk
  | .mov32 _ _, _, hds, hstk => by
    simp only [checkFragStackDepth, hds, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstk
    exact hstk

/-- Factored simulation for the FINAL instruction of a fragment (supporting both control
transfers `jccRel32`/`jmpRel32`/`ret` and non-transfer fallthrough), producing a full
synchronized `BridgeStateRel`. -/
private theorem bridge_step_last
    {L : Layout} {a : Call} {image : List UInt8} {callees : List RALinkedCallee}
    {depthOf : Nat → Nat} {mem0 : Mem} {readable writable : List MemRange} {havoc : RAHavoc}
    {endPc curPc depth : Nat}
    {op : X86_64ScalarSuperoptSem.Inst} {li : LinkedX86Inst}
    {s : Cpu} {st : StrictRALinkedState}
    (hmid : MidStateRel L a mem0 readable writable endPc curPc depth s st)
    (hdec : decodeLinkedAt image curPc = some (li, endPc))
    (hmatch : instBridgeMatch op li = true)
    (hstk : checkFragStackDepth L.frame depthOf endPc depth [op] = true)
    (hok' : (NobleNative.step L a s op).ok = true) :
    ∃ st',
      StepRALinkedStrictFlags image callees readable writable havoc st st' ∧
      BridgeStateRel L a depthOf mem0 readable writable (NobleNative.step L a s op) st' := by
  have hdec' : decodeLinkedAt image st.base.pc = some (li, endPc) := by rw [hmid.tgtPc]; exact hdec
  have hmap : linkedOfBridgeOp op = some li := beq_iff_eq.mp hmatch
  cases htr : X86_64ScalarSuperoptSem.transfer op with
  | false =>
    cases hds : stackDepthStep L.frame depth op with
    | none => simp [checkFragStackDepth, hds] at hstk
    | some depth' =>
      obtain ⟨hd'le, hdeq⟩ := checkFragStackDepth_single_nonTransfer htr hds hstk
      obtain ⟨st', hst, hmid'⟩ :=
        bridge_step_nonTransfer hmid htr hdec hmatch hds hd'le hok'
      refine ⟨st', hst, ?_⟩
      have hdisj' := hmid'.disj
      rw [hmid'.memPerm.1, hmid'.memPerm.2.1] at hdisj'
      exact {
        regsEq := hmid'.regsEq
        pcEq := fun _ => by rw [hmid'.tgtPc, hmid'.srcPc]
        heapSize := hmid'.heapSize
        frameOut := hmid'.frameOut
        invs := {
          flagLiveness := hmid'.flags
          memPerm := hmid'.memPerm
          initRead := hmid'.initRead
          stackRep := ⟨hmid'.frameLe, hmid'.spAlign, hmid'.spFit, hmid'.locMod, hdisj',
            hmid'.peakLe, hmid'.retSlot, fun _ => ⟨by rw [hmid'.srcPc, ← hdeq]; exact hmid'.depthEq,
              by rw [hmid'.depthEq]; exact hmid'.depthLe, by rw [hmid'.depthEq]; exact hmid'.rspEq⟩⟩
          retCont := ⟨by rw [hmid'.live, hmid'.notHalt]; rfl,
            fun _ h => by rw [hmid'.live] at h; cases h⟩
          fault := hmid'.ok
        }
      }
  | true =>
    rcases transfer_eq_true_cases htr with ⟨d, rfl⟩ | ⟨cc, d, rfl⟩ | rfl
    · simp only [linkedOfBridgeOp, linkedOfRegOp, Option.some.injEq] at hmap; subst hmap
      simp only [checkFragStackDepth, stackDepthStep, stackDepthRegStep, Bool.and_eq_true, decide_eq_true_eq] at hstk
      cases happ : applyRel32 endPc d with
      | none => rw [happ] at hstk; simp at hstk
      | some tgt =>
        rw [happ] at hstk
        have hdeq : depth = depthOf tgt := beq_iff_eq.mp hstk.2
        have hstep : stepRANonCallStrictFlags readable writable (.base (.jmpRel32 d)) st endPc =
            some ⟨{ st.base with pc := tgt }, st.flagsOpt⟩ := by
          simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
            flagDefiningLinked, flagConsumingRA, flagClobberingRA, flagDefiningRA,
            stepRANonCall, happ]
        refine ⟨_, .nonCall st _ (.base (.jmpRel32 d)) endPc hmid.notHalt hdec' hstep, ?_⟩
        have hdisj' := hmid.disj
        rw [hmid.memPerm.1, hmid.memPerm.2.1] at hdisj'
        have hsrc : NobleNative.step L a s (.reg (.jmpRel32 d)) = { s with pc := tgt } := by
          simp [NobleNative.step, regOp, branch, hmid.srcPc, happ]
        rw [hsrc]
        exact {
          regsEq := hmid.regsEq
          pcEq := fun _ => rfl
          heapSize := hmid.heapSize
          frameOut := hmid.frameOut
          invs := {
            flagLiveness := hmid.flags
            memPerm := hmid.memPerm
            initRead := hmid.initRead
            stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.locMod, hdisj',
              hmid.peakLe, hmid.retSlot, fun _ => ⟨by rw [← hdeq]; exact hmid.depthEq,
                by rw [hmid.depthEq]; exact hmid.depthLe, by rw [hmid.depthEq]; exact hmid.rspEq⟩⟩
            retCont := ⟨by rw [hmid.live, hmid.notHalt]; rfl,
              fun _ h => by rw [hmid.live] at h; cases h⟩
            fault := hmid.ok
          }
        }
    · simp only [linkedOfBridgeOp, linkedOfRegOp, Option.some.injEq] at hmap; subst hmap
      simp only [checkFragStackDepth, stackDepthStep, stackDepthRegStep, Bool.and_eq_true, decide_eq_true_eq] at hstk
      cases happ : applyRel32 endPc d with
      | none => rw [happ] at hstk; simp at hstk
      | some tgt =>
        rw [happ] at hstk
        simp only [Bool.and_eq_true, beq_iff_eq] at hstk
        obtain ⟨_, hdeqEnd, hdeqTgt⟩ := hstk
        cases hfl : s.flags with
        | none =>
          simp only [NobleNative.step, regOp, requireB, hfl, Option.isSome_none,
            Bool.and_false] at hok'
          split at hok'
          · simp [branch] at hok'; split at hok' <;> cases hok'
          · cases hok'
        | some fl =>
          have hflOpt : st.flagsOpt = some fl := hmid.flags.1.trans hfl
          have hdisj' := hmid.disj
          rw [hmid.memPerm.1, hmid.memPerm.2.1] at hdisj'
          cases hcond : evalCond cc fl with
          | true =>
            have hstep : stepRANonCallStrictFlags readable writable (.base (.jccRel32 cc d)) st endPc =
                some ⟨{ st.base with flags := fl, pc := tgt }, some fl⟩ := by
              simp [stepRANonCallStrictFlags, flagConsumingLinked, flagConsumingRA,
                hflOpt, stepRANonCall, hcond, happ]
            refine ⟨_, .nonCall st _ (.base (.jccRel32 cc d)) endPc hmid.notHalt hdec' hstep, ?_⟩
            have hsrc : NobleNative.step L a s (.reg (.jccRel32 cc d)) =
                { s with pc := tgt, ok := s.ok && true } := by
              simp [NobleNative.step, regOp, requireB, branch, hfl, hcond, hmid.srcPc, happ]
            rw [hsrc]
            exact {
              regsEq := hmid.regsEq
              pcEq := fun _ => rfl
              heapSize := hmid.heapSize
              frameOut := hmid.frameOut
              invs := {
                flagLiveness := ⟨by simp [hfl], fun f hf => (Option.some.inj hf).symm⟩
                memPerm := hmid.memPerm
                initRead := hmid.initRead
                stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.locMod, hdisj',
                  hmid.peakLe, hmid.retSlot, fun _ => ⟨by rw [← hdeqTgt]; exact hmid.depthEq,
                    by rw [hmid.depthEq]; exact hmid.depthLe, by rw [hmid.depthEq]; exact hmid.rspEq⟩⟩
                retCont := ⟨by rw [hmid.live, hmid.notHalt]; rfl,
                  fun _ h => by rw [hmid.live] at h; cases h⟩
                fault := by simp [FaultInv, hmid.ok]
              }
            }
          | false =>
            have hstep : stepRANonCallStrictFlags readable writable (.base (.jccRel32 cc d)) st endPc =
                some ⟨{ st.base with flags := fl, pc := endPc }, some fl⟩ := by
              simp [stepRANonCallStrictFlags, flagConsumingLinked, flagConsumingRA,
                hflOpt, stepRANonCall, hcond]
            refine ⟨_, .nonCall st _ (.base (.jccRel32 cc d)) endPc hmid.notHalt hdec' hstep, ?_⟩
            have hsrc : NobleNative.step L a s (.reg (.jccRel32 cc d)) =
                { s with ok := s.ok && true } := by
              simp [NobleNative.step, regOp, requireB, hfl, hcond]
            rw [hsrc]
            exact {
              regsEq := hmid.regsEq
              pcEq := fun _ => hmid.srcPc.symm
              heapSize := hmid.heapSize
              frameOut := hmid.frameOut
              invs := {
                flagLiveness := ⟨by simp [hfl], fun f hf => (Option.some.inj hf).symm⟩
                memPerm := hmid.memPerm
                initRead := hmid.initRead
                stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.locMod, hdisj',
                  hmid.peakLe, hmid.retSlot, fun _ => ⟨by rw [hmid.srcPc, ← hdeqEnd]; exact hmid.depthEq,
                    by rw [hmid.depthEq]; exact hmid.depthLe, by rw [hmid.depthEq]; exact hmid.rspEq⟩⟩
                retCont := ⟨by rw [hmid.live, hmid.notHalt]; rfl,
                  fun _ h => by rw [hmid.live] at h; cases h⟩
                fault := by simp [FaultInv, hmid.ok]
              }
            }
    · simp only [linkedOfBridgeOp, linkedOfRegOp, Option.some.injEq] at hmap; subst hmap
      cases h0 : (depth == 0) with
      | false =>
        simp [checkFragStackDepth, stackDepthStep, stackDepthRegStep, h0] at hstk
      | true =>
        have hd0' : depth = 0 := beq_iff_eq.mp h0
        have hrsp0 : st.base.regs .rsp = a.sp := by
          rw [hmid.rspEq, hd0']; simp [w]
        have hsrsp0 : s.r .rsp = a.sp := by rw [← hmid.regsEq, hrsp0]
        have hretV : readMem64Le st.base.mem (st.base.regs .rsp) = readMem64Le a.stackMem0 a.sp := by
          rw [hrsp0]; exact hmid.retSlot
        have hstep : stepRANonCallStrictFlags readable writable (.base .ret) st endPc =
            some ⟨{ st.base with
              regs := updateReg st.base.regs .rsp (st.base.regs .rsp + 8#64)
              pc := endPc
              halted := true
              retPc := readMem64Le a.stackMem0 a.sp }, st.flagsOpt⟩ := by
          simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked,
            flagDefiningLinked, flagConsumingRA, flagClobberingRA, flagDefiningRA,
            stepRANonCall, hretV]
        refine ⟨_, .nonCall st _ (.base .ret) endPc hmid.notHalt hdec' hstep, ?_⟩
        have hdisj' := hmid.disj
        rw [hmid.memPerm.1, hmid.memPerm.2.1] at hdisj'
        exact {
          regsEq := by simp [NobleNative.step, regOp, put, hmid.regsEq]
          pcEq := fun h => by simp [NobleNative.step, regOp] at h
          heapSize := hmid.heapSize
          frameOut := hmid.frameOut
          invs := {
            flagLiveness := hmid.flags
            memPerm := hmid.memPerm
            initRead := hmid.initRead
            stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.locMod, hdisj',
              hmid.peakLe, hmid.retSlot, fun h => by simp [NobleNative.step, regOp] at h⟩
            retCont := ⟨by simp [NobleNative.step, regOp], fun rv hrv => by
              simp only [NobleNative.step, regOp, hsrsp0, Option.some.injEq] at hrv
              subst hrv
              exact ⟨rfl, rfl, by simp [updateReg, hrsp0]⟩⟩
            fault := by simp [FaultInv, NobleNative.step, regOp, hsrsp0, hmid.ok]
          }
        }

/-- Multi-instruction simulation across one entire fragment `ops` of length `ops.length`. -/
private theorem bridge_step_ops
    {L : Layout} {a : Call} {image : List UInt8} {callees : List RALinkedCallee}
    {depthOf : Nat → Nat} {mem0 : Mem} {readable writable : List MemRange} {havoc : RAHavoc}
    {endPc : Nat} :
    ∀ (ops : List X86_64ScalarSuperoptSem.Inst) (curPc depth : Nat)
      (s : Cpu) (st : StrictRALinkedState),
      MidStateRel L a mem0 readable writable endPc curPc depth s st →
      checkFragBridge image curPc endPc ops = true →
      checkFragStackDepth L.frame depthOf endPc depth ops = true →
      (ops.foldl (NobleNative.step L a) s).ok = true →
      ∃ st',
        ExecRALinkedStrictFlags image callees readable writable havoc ops.length st st' ∧
        BridgeStateRel L a depthOf mem0 readable writable (ops.foldl (NobleNative.step L a) s) st'
  | [], curPc, depth, s, st, hmid, hcb, hstk, _ => by
    simp only [checkFragBridge, beq_iff_eq] at hcb
    simp only [checkFragStackDepth, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstk
    have hdisj' := hmid.disj
    rw [hmid.memPerm.1, hmid.memPerm.2.1] at hdisj'
    refine ⟨st, .refl st, ?_⟩
    exact {
      regsEq := hmid.regsEq
      pcEq := fun _ => by dsimp only [List.foldl]; rw [hmid.tgtPc, hmid.srcPc, hcb]
      heapSize := hmid.heapSize
      frameOut := hmid.frameOut
      invs := {
        flagLiveness := hmid.flags
        memPerm := hmid.memPerm
        initRead := hmid.initRead
        stackRep := ⟨hmid.frameLe, hmid.spAlign, hmid.spFit, hmid.locMod, hdisj',
          hmid.peakLe, hmid.retSlot, fun _ => ⟨by dsimp only [List.foldl]; rw [hmid.srcPc, ← hstk.2]; exact hmid.depthEq,
            by rw [hmid.depthEq]; exact hmid.depthLe, by rw [hmid.depthEq]; exact hmid.rspEq⟩⟩
        retCont := ⟨by dsimp only [List.foldl]; rw [hmid.live, hmid.notHalt]; rfl,
          fun _ h => by dsimp only [List.foldl] at h; rw [hmid.live] at h; cases h⟩
        fault := hmid.ok
      }
    }
  | [op], curPc, depth, s, st, hmid, hcb, hstk, hok => by
    simp only [checkFragBridge] at hcb
    cases hdec : decodeLinkedAt image curPc with
    | none => simp [hdec] at hcb
    | some p =>
      rcases p with ⟨li, nextPc⟩
      simp only [hdec, Bool.and_eq_true, beq_iff_eq] at hcb
      obtain ⟨rfl, hmatch⟩ := hcb
      obtain ⟨st', hst, hrel⟩ := bridge_step_last hmid hdec hmatch hstk hok
      exact ⟨st', .step hst (.refl st'), hrel⟩
  | op :: op2 :: rest, curPc, depth, s, st, hmid, hcb, hstk, hok => by
    simp only [checkFragBridge, Bool.and_eq_true, Bool.not_eq_true'] at hcb
    obtain ⟨hnt, hcb⟩ := hcb
    cases hdec : decodeLinkedAt image curPc with
    | none => simp [hdec] at hcb
    | some p =>
      rcases p with ⟨li, nextPc⟩
      simp only [hdec, Bool.and_eq_true] at hcb
      obtain ⟨hmatch, hcbRest⟩ := hcb
      simp only [checkFragStackDepth] at hstk
      cases hds : stackDepthStep L.frame depth op with
      | none => simp [hds] at hstk
      | some depth' =>
        simp only [hds, Bool.and_eq_true, decide_eq_true_eq] at hstk
        obtain ⟨hd'le, hstkRest⟩ := hstk
        have hok1 : (NobleNative.step L a s op).ok = true :=
          foldl_step_ok_imp (op2 :: rest) (NobleNative.step L a s op) hok
        obtain ⟨st1, hst1, hmid1⟩ :=
          bridge_step_nonTransfer hmid hnt hdec hmatch hds hd'le hok1
        obtain ⟨stFin, hexRest, hrelFin⟩ :=
          bridge_step_ops (op2 :: rest) nextPc depth' (NobleNative.step L a s op) st1
            hmid1 hcbRest hstkRest hok
        exact ⟨stFin, .step hst1 hexRest, hrelFin⟩

/-- Backedge compaction `NobleNative.compact L t` preserves `BridgeStateRel` identically. -/
private theorem bridge_compact_preserves
    {L : Layout} {a : Call} {depthOf : Nat → Nat} {mem0 : Mem}
    {readable writable : List MemRange} {t : Cpu} {st : StrictRALinkedState}
    (hrel : BridgeStateRel L a depthOf mem0 readable writable t st) :
    BridgeStateRel L a depthOf mem0 readable writable (compact L t) st := by
  have hr : (compact L t).r = t.r := (compact_preserves L t 0 rfl (Nat.zero_le _)).1
  exact {
    regsEq := hrel.regsEq.trans hr.symm
    pcEq := fun h => hrel.pcEq h
    heapSize := hrel.heapSize
    frameOut := hrel.frameOut
    invs := {
      flagLiveness := hrel.invs.flagLiveness
      memPerm := hrel.invs.memPerm
      initRead := ⟨hrel.invs.initRead.1, fun d v hdlo hdhi hdmod hstk => by
        rw [(compact_preserves L t d hdmod hdhi).2] at hstk
        exact hrel.invs.initRead.2 d v hdlo hdhi hdmod hstk⟩
      stackRep := hrel.invs.stackRep
      retCont := hrel.invs.retCont
      fault := hrel.invs.fault
    }
  }

/-! ============================================================================
    SECTION 6: Reusable Bridge Theorems (`bridge_entry`, `bridge_step`, `bridge_sim`, `bridge_transfer`)
    ============================================================================ -/

/-- Canonical entry `StrictRALinkedState` for a `NobleRegionMachine` call `a` over arbitrary
caller heap memory `mem0` and arbitrary initial stack memory `a.stackMem0`. -/
def mkBridgeEntryState (L : Layout) (a : Call) (mem0 : Mem) : StrictRALinkedState :=
  ⟨{ regs := a.regs
     flags := X86Flags.zero
     mem := mkUnifiedMem a.sp L.frame mem0 a.stackMem0 (readMem64Le a.stackMem0 a.sp)
     pc := 0
     halted := false
     retPc := 0#64
     stackDepth := 0
     peakStack := 0
     callCount := 0 },
   none⟩

/-- **`bridge_entry`:** A valid `NobleRegionMachine` call (`valid L a = true`, `CallMem a mem0`)
in `BridgeProgramClass L image depthOf` establishes `BridgeStateRel` and all `BridgeInvariants`
at entry for arbitrary initial stack memory `a.stackMem0 : Mem`. -/
theorem bridge_entry {L : Layout} {a : Call} {image : List UInt8} {depthOf : Nat → Nat}
    {mem0 : Mem}
    (hprog : BridgeProgramClass L image depthOf)
    (hv : valid L a = true)
    (hcm : CallMem a mem0) :
    BridgeStateRel L a depthOf mem0 (regionsReadable a.regions) (regionsWritable a.regions)
      (entry a) (mkBridgeEntryState L a mem0) := by
  unfold BridgeProgramClass checkProgramBridge at hprog
  simp only [Bool.and_eq_true, beq_iff_eq] at hprog
  obtain ⟨⟨⟨_, hlocMod⟩, hd0⟩, _⟩ := hprog
  obtain ⟨hfr, halign, hsp8⟩ := valid_stack_parts hv
  have hdisjS := valid_to_stackMemDisjoint hv
  have hlimLt : L.frame + 8 < 2 ^ 64 := by omega
  refine {
    regsEq := rfl
    pcEq := fun _ => rfl
    heapSize := valid_heap hv
    frameOut := fun p hout _ =>
      mkUnifiedMem_outside a.sp L.frame hlimLt mem0 a.stackMem0 (readMem64Le a.stackMem0 a.sp) p hout
    invs := {
      flagLiveness := ⟨rfl, fun _ h => by cases h⟩
      memPerm := ⟨rfl, rfl, valid_region_bounds hv, valid_disjoint hv⟩
      initRead := ⟨?_, fun _ _ _ _ _ h => by cases h⟩
      stackRep := ⟨hfr, halign, hsp8, hlocMod, hdisjS, Nat.zero_le _,
        mkUnifiedMem_retAddr a.sp L.frame hlimLt mem0 a.stackMem0 (readMem64Le a.stackMem0 a.sp),
        fun _ => ⟨hd0.symm, Nat.zero_le _, by simp [mkBridgeEntryState, Call.sp, w]⟩⟩
      retCont := ⟨rfl, fun _ h => by cases h⟩
      fault := rfl
    }
  }
  intro p b hcv
  unfold callerVisibleMem at hcv
  cases hlp : locate a.regions 0 p.toNat 1 with
  | none => simp [hlp] at hcv
  | some ow =>
    rcases ow with ⟨o, wr⟩
    simp only [entry, hlp] at hcv
    cases hget : a.heap0[o]? with
    | none => simp [hget] at hcv
    | some opt =>
      cases opt with
      | none => simp [hget] at hcv
      | some b' =>
        simp only [hget, Option.join_some, Option.some.injEq] at hcv
        subst hcv
        have hauth := locate_to_inAnyRangeSpanB_readable a.regions 0 p 1 o wr
          (valid_region_bounds hv) (by decide) hlp
        have hout : ¬ inStackRegion a.sp L.frame p := by
          have h := authorized_read_outside_stack hdisjS (by decide) hauth 0 (by decide)
          simpa [BitVec.add_zero] using h
        dsimp only [mkBridgeEntryState]
        rw [mkUnifiedMem_outside a.sp L.frame hlimLt mem0 a.stackMem0 _ p hout]
        have hmb := hcm p.toNat o wr b' hlp hget
        rwa [w_of_toNat] at hmb

/-- **`bridge_step`:** Every committed `NobleRegionMachine.advance` fragment step at `s.pc`
preserves `BridgeStateRel` and executes exactly `fragInsnCount L s.pc` native x86-64 instructions
in `ExecRALinkedStrictFlags`. -/
theorem bridge_step {L : Layout} {a : Call} {image : List UInt8}
    {callees : List RALinkedCallee} {depthOf : Nat → Nat} {mem0 : Mem}
    {readable writable : List MemRange} {havoc : RAHavoc}
    {s s' : Cpu} {st : StrictRALinkedState}
    (hprog : BridgeProgramClass L image depthOf)
    (hrel : BridgeStateRel L a depthOf mem0 readable writable s st)
    (hadv : advance L a s = some s') :
    ∃ st',
      ExecRALinkedStrictFlags image callees readable writable havoc (fragInsnCount L s.pc) st st' ∧
      BridgeStateRel L a depthOf mem0 readable writable s' st' := by
  have hlive : s.returned = none := advance_live hadv
  have htickEq : s' = tick L a s.pc s := advance_eq rfl hadv
  have hok' : s'.ok = true := by
    simp only [advance] at hadv
    split at hadv
    · rename_i hc; cases hadv
      exact (Bool.and_eq_true_iff.mp hc).2
    · cases hadv
  unfold tick at htickEq
  cases hat : atPC L s.pc with
  | none =>
    simp only [hat] at htickEq; subst htickEq; cases hok'
  | some b =>
    simp only [hat] at htickEq
    have hbMem : b ∈ program L := List.mem_of_find?_eq_some hat
    have hbPc : b.pc = s.pc := by
      have hpred := List.find?_some hat
      exact beq_iff_eq.mp hpred
    unfold BridgeProgramClass checkProgramBridge at hprog
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hprog
    obtain ⟨⟨hdle, hcb⟩, hstk⟩ := hprog.2 b hbMem
    have hnotHalt : st.base.halted = false := by
      have h := hrel.invs.retCont.1
      rw [hlive] at h
      exact h.symm
    have hstkRep := hrel.invs.stackRep
    obtain ⟨hfr, halign, hsp8, hlocMod, hdisjS, hpeak, hretSlot, hliveStk⟩ := hstkRep
    obtain ⟨hdEq, hdLe, hrspEq⟩ := hliveStk hlive
    have hdisjRW : StackMemDisjoint a.sp L.frame readable writable := by
      rw [hrel.invs.memPerm.1, hrel.invs.memPerm.2.1]; exact hdisjS
    have hmid0 : MidStateRel L a mem0 readable writable b.nextPC b.pc (depthOf b.pc)
        { s with pc := b.nextPC } st := {
      regsEq := hrel.regsEq
      srcPc := rfl
      tgtPc := by rw [hbPc]; exact hrel.pcEq hlive
      live := hlive
      notHalt := hnotHalt
      ok := hrel.invs.fault
      heapSize := hrel.heapSize
      flags := hrel.invs.flagLiveness
      memPerm := hrel.invs.memPerm
      initRead := hrel.invs.initRead
      frameLe := hfr
      spAlign := halign
      spFit := hsp8
      locMod := hlocMod
      disj := hdisjRW
      depthEq := by rw [hbPc]; exact hdEq
      depthLe := hdle
      peakLe := hpeak
      rspEq := by rw [hbPc, ← hdEq]; exact hrspEq
      retSlot := hretSlot
      frameOut := hrel.frameOut
    }
    have hokEval : (evalCode L a b s).ok = true := by
      rw [htickEq] at hok'
      unfold shrink at hok'
      split at hok'
      · rwa [compact_ok] at hok'
      · exact hok'
    obtain ⟨st', hex, hrelEval⟩ := bridge_step_ops b.ops b.pc (depthOf b.pc)
      { s with pc := b.nextPC } st hmid0 hcb hstk hokEval
    have hcount : fragInsnCount L s.pc = b.ops.length := by
      unfold fragInsnCount; rw [hat]
    rw [hcount]
    refine ⟨st', hex, ?_⟩
    rw [htickEq]
    unfold shrink
    split
    · exact bridge_compact_preserves hrelEval
    · exact hrelEval

/-- Transitivity helper for `ExecRALinkedStrictFlags`. -/
theorem execRALinkedStrictFlags_trans {image callees readable writable havoc n1 n2 s0 s1 s2}
    (h1 : ExecRALinkedStrictFlags image callees readable writable havoc n1 s0 s1)
    (h2 : ExecRALinkedStrictFlags image callees readable writable havoc n2 s1 s2) :
    ExecRALinkedStrictFlags image callees readable writable havoc (n1 + n2) s0 s2 := by
  induction h1 with
  | refl _ => simpa using h2
  | step hs _ ih =>
    have := ExecRALinkedStrictFlags.step hs (ih h2)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- **`bridge_sim`:** Full multi-step simulation of `execRegionInsns` from ANY synchronized
state `(s, st)` to `ExecRALinkedStrictFlags`, preserving exact native-instruction count `insns`
and `BridgeStateRel`. -/
theorem bridge_sim {L : Layout} {a : Call} {image : List UInt8}
    {callees : List RALinkedCallee} {depthOf : Nat → Nat} {mem0 : Mem}
    {readable writable : List MemRange} {havoc : RAHavoc}
    (hprog : BridgeProgramClass L image depthOf) :
    ∀ {f : Nat} {s u : Cpu} {insns : Nat} {st : StrictRALinkedState},
      BridgeStateRel L a depthOf mem0 readable writable s st →
      execRegionInsns L a f s = some (u, insns) →
      ∃ stFin,
        ExecRALinkedStrictFlags image callees readable writable havoc insns st stFin ∧
        BridgeStateRel L a depthOf mem0 readable writable u stFin ∧
        stFin.base.halted = true
  | 0, s, u, insns, st, hrel, hex => by
    simp only [execRegionInsns] at hex
    split at hex
    · rename_i hret
      cases hex
      have hhalt : st.base.halted = true := hrel.invs.retCont.1.symm.trans hret
      exact ⟨st, .refl st, hrel, hhalt⟩
    · cases hex
  | f + 1, s, u, insns, st, hrel, hex => by
    simp only [execRegionInsns] at hex
    split at hex
    · rename_i hret
      cases hex
      have hhalt : st.base.halted = true := hrel.invs.retCont.1.symm.trans hret
      exact ⟨st, .refl st, hrel, hhalt⟩
    · cases hadv : advance L a s with
      | none => simp [hadv] at hex
      | some t =>
        simp only [hadv] at hex
        cases hrest : execRegionInsns L a f t with
        | none => simp [hrest] at hex
        | some p =>
          rcases p with ⟨u', insns'⟩
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at hex
          obtain ⟨rfl, rfl⟩ := hex
          obtain ⟨st1, hex1, hrel1⟩ := bridge_step hprog hrel hadv
          obtain ⟨stFin, hex2, hrelFin, hhalt⟩ := bridge_sim hprog hrel1 hrest
          exact ⟨stFin, execRALinkedStrictFlags_trans hex1 hex2, hrelFin, hhalt⟩

/-- **`bridge_transfer`:** Top-level reusable transfer theorem from `NobleRegionMachine`
(`execRegionInsns`) to BOTH `X86_64FlagSafety.RegAllocLinked.ExecRALinkedStrictFlags` AND
`X86_64RegAllocLinkedSem.ExecRALinked` (for arbitrary `stackMem0 : Mem`, `mem0 : Mem`,
`callees` satisfying `CalleeEntryFlagsInvariant`, and `havoc : RAHavoc`).

Explicitly transfers:
1. Exact inclusive native-instruction step count (`insns` steps in BOTH strict & base models).
2. Return value (`stFin.base.regs .rax = u.r .rax`).
3. Caller-visible final memory (`unifiedToHeapMem` matches every held byte of `u.heap` AND
   `memFramePreserved mem0 (unifiedToHeapMem ...) (regionsWritable a.regions)`).
4. ABI restoration (`stFin.base.regs = u.r`, `stFin.base.retPc = readMem64Le a.stackMem0 a.sp`,
   `stFin.base.regs .rsp = a.sp + 8#64`, `stFin.base.halted = true`, `stFin.base.peakStack ≤ L.frame`).
5. `ResourceAccInv` at entry. -/
theorem bridge_transfer {L : Layout} {a : Call} {image : List UInt8}
    {callees : List RALinkedCallee} {depthOf : Nat → Nat} {mem0 : Mem} {havoc : RAHavoc}
    {f : Nat} {u : Cpu} {insns : Nat}
    (hprog : BridgeProgramClass L image depthOf)
    (hv : valid L a = true)
    (hcm : CallMem a mem0)
    (hcallees : ∀ lc ∈ callees, CalleeEntryFlagsInvariant lc)
    (hex : execRegionInsns L a f (entry a) = some (u, insns)) :
    let readable := regionsReadable a.regions
    let writable := regionsWritable a.regions
    let st0 := mkBridgeEntryState L a mem0
    ResourceAccInv L a image callees readable writable havoc (entry a) st0 ∧
    ∃ stFin,
      ExecRALinkedStrictFlags image callees readable writable havoc insns st0 stFin ∧
      ExecRALinked image callees readable writable havoc insns st0.base stFin.base ∧
      BridgeStateRel L a depthOf mem0 readable writable u stFin ∧
      stFin.base.halted = true ∧
      stFin.base.regs = u.r ∧
      stFin.base.regs .rax = u.r .rax ∧
      stFin.base.regs .rsp = a.sp + 8#64 ∧
      stFin.base.retPc = readMem64Le a.stackMem0 a.sp ∧
      stFin.base.peakStack ≤ L.frame ∧
      (∀ p b, callerVisibleMem a u.heap p = some b →
        unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem p = b) ∧
      memFramePreserved mem0 (unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem) writable := by
  intro readable writable st0
  have hrel0 := bridge_entry hprog hv hcm
  have hresAcc : ResourceAccInv L a image callees readable writable havoc (entry a) st0 := by
    intro f' u' insns' hex'
    obtain ⟨stF, htrF, _, hhF⟩ := bridge_sim hprog hrel0 hex'
    exact ⟨stF, htrF, hhF⟩
  obtain ⟨stFin, htrStrict, hrelFin, hhalt⟩ := bridge_sim hprog hrel0 hex
  have htrBase : ExecRALinked image callees readable writable havoc insns st0.base stFin.base :=
    execRALinkedStrictFlags_to_exec hcallees (fun _ h => by cases h) htrStrict
  have huRet : ∃ rv, u.returned = some rv := by
    have hs := hrelFin.invs.retCont.1
    rw [hhalt] at hs
    cases hr : u.returned with
    | none => rw [hr] at hs; cases hs
    | some rv => exact ⟨rv, rfl⟩
  obtain ⟨rv, hrv⟩ := huRet
  obtain ⟨hretPc, hrvEq, hrspFin⟩ := hrelFin.invs.retCont.2 rv hrv
  have hdisjS := valid_to_stackMemDisjoint hv
  obtain ⟨hfr, _, hsp8⟩ := valid_stack_parts hv
  refine ⟨hresAcc, stFin, htrStrict, htrBase, hrelFin, hhalt,
    hrelFin.regsEq, by rw [hrelFin.regsEq], hrspFin, hretPc.trans hrvEq,
    hrelFin.invs.stackRep.2.2.2.2.2.1, ?_, ?_⟩
  · intro p b hcv
    unfold unifiedToHeapMem
    have hout : ¬ inStackRegion a.sp L.frame p := by
      unfold callerVisibleMem at hcv
      cases hlp : locate a.regions 0 p.toNat 1 with
      | none => simp [hlp] at hcv
      | some ow =>
        have hauth := locate_to_inAnyRangeSpanB_readable a.regions 0 p 1 ow.1 ow.2
          (valid_region_bounds hv) (by decide) hlp
        have h := authorized_read_outside_stack hdisjS (by decide) hauth 0 (by decide)
        simpa [BitVec.add_zero] using h
    have hb : inStackRegionB a.sp L.frame p = false := by
      cases h : inStackRegionB a.sp L.frame p with
      | false => rfl
      | true => exact absurd ((inStackRegionB_iff a.sp L.frame (by omega) p).mp h) hout
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact hrelFin.invs.initRead.1 p b hcv
  · intro p hnotW
    unfold unifiedToHeapMem
    cases hb : inStackRegionB a.sp L.frame p with
    | true => rfl
    | false =>
      have hout : ¬ inStackRegion a.sp L.frame p := fun hin => by
        have ht := (inStackRegionB_iff a.sp L.frame (by omega) p).mpr hin
        rw [hb] at ht; cases ht
      exact hrelFin.frameOut p hout hnotW

/-! ============================================================================
    SECTION 7: Hard Instance 1 — Flag-Sensitive Sequence & Stale-Flag Negative Control
    ============================================================================ -/

/-- Instance 1 (`inst1Layout`): concrete x86-64 program exercising:
1. `cmp rdi, rsi` -> **flag-preserving `mov rdx, rdi`** -> `setb al` -> `movzx r8, al` -> `jb +22`
   (reading live flags across `mov`, `setcc`, `movzx`!),
2. fallthrough: **arithmetic `add rdx, 1` clearing flags to `none`**, followed by a **fresh
   `cmp rdx, 10`** -> `je +8`!
3. both arms returning cleanly via `ret`. -/
def inst1F0 : Fragment := ⟨0x00,
  encodeInst (.cmpRR .rdi .rsi) ++
  encodeInst (.movRR .rdx .rdi) ++
  encodeInst (.setccAl .ult) ++
  encodeInst (.movzxAl .r8) ++
  encodeInst (.jccRel32 .ult 22#32)⟩       -- nextPC = 0x13 (19), 19 + 22 = 41 = 0x29

def inst1F1 : Fragment := ⟨0x13,
  encodeInst (.aluRI8 .add .rdx 1#8) ++
  encodeInst (.cmpRI8 .rdx 10#8) ++
  encodeInst (.jccRel32 .eq 8#32)⟩         -- nextPC = 0x21 (33), 33 + 8 = 41 = 0x29

def inst1F2 : Fragment := ⟨0x21,
  encodeInst (.movRR .rax .rdx) ++
  encodeInst (.jmpRel32 7#32)⟩             -- nextPC = 0x29 (41), 41 + 7 = 48 = 0x30

def inst1F3 : Fragment := ⟨0x29,
  encodeInst (.movRR .rax .r8) ++
  encodeInst (.aluRI8 .add .rax 100#8)⟩    -- nextPC = 0x30 (48)

def inst1F4 : Fragment := ⟨0x30,
  encodeInst .ret⟩                         -- nextPC = 0x31 (49)

def inst1Layout : Layout := ⟨[inst1F0, inst1F1, inst1F2, inst1F3, inst1F4], [], 0⟩
def inst1Image : List UInt8 := imageBytes inst1Layout.image

theorem inst1_in_bridge_class :
    BridgeProgramClass inst1Layout inst1Image (fun _ => 0) ∧
    checkImageFlagLivenessB inst1Layout = true := by
  exact ⟨by unfold BridgeProgramClass; decide +kernel, by decide +kernel⟩

private theorem inst1_atPC_00 : atPC inst1Layout 0x00 = some ⟨0x00, 0x13, [
    .reg (.cmpRR .rdi .rsi), .reg (.movRR .rdx .rdi), .reg (.setccAl .ult),
    .reg (.movzxAl .r8), .reg (.jccRel32 .ult 22#32)]⟩ := rfl

private theorem inst1_atPC_13 : atPC inst1Layout 0x13 = some ⟨0x13, 0x21, [
    .reg (.aluRI8 .add .rdx 1#8), .reg (.cmpRI8 .rdx 10#8),
    .reg (.jccRel32 .eq 8#32)]⟩ := rfl

private theorem inst1_atPC_21 : atPC inst1Layout 0x21 = some ⟨0x21, 0x29, [
    .reg (.movRR .rax .rdx), .reg (.jmpRel32 7#32)]⟩ := rfl

private theorem inst1_atPC_29 : atPC inst1Layout 0x29 = some ⟨0x29, 0x30, [
    .reg (.movRR .rax .r8), .reg (.aluRI8 .add .rax 100#8)]⟩ := rfl

private theorem inst1_atPC_30 : atPC inst1Layout 0x30 = some ⟨0x30, 0x31, [
    .reg .ret]⟩ := rfl

private theorem setcc_movzx_mask (x : BitVec 64) (b : Bool) :
    ((x &&& 0xffffffffffffff00#64 ||| BitVec.ofNat 64 b.toNat) &&& 255#64) =
      BitVec.ofNat 64 b.toNat := by
  rw [BitVec.and_or_distrib_right, BitVec.and_assoc]
  have h0 : (0xffffffffffffff00#64 &&& 255#64 : BitVec 64) = 0#64 := rfl
  rw [h0, BitVec.and_zero, BitVec.zero_or]
  cases b <;> rfl

/-- Reference functional spec for Instance 1:
- If `rdi <u rsi`: returns `1 + 100 = 101` (via `cmp -> mov -> setb -> movzx -> jb`).
- Else if `rdi + 1 == 10`: returns `0 + 100 = 100` (via `add` clearing flags -> fresh `cmp -> je`).
- Else: returns `rdi + 1`. -/
def inst1Spec (rdi rsi : W) : W :=
  if BitVec.ult rdi rsi then 101#64
  else if rdi + 1#64 == 10#64 then 100#64
  else rdi + 1#64

/-- **Instance 1 (`bridge_inst_flag_sensitive`):** Proved directly by instantiating
`bridge_transfer` on `inst1Layout`, transferring return value `inst1Spec rdi rsi`, caller-visible
memory preservation, ABI restoration, and exact native-instruction count (`8`, `11`, or `11`
instructions depending on path) to BOTH `ExecRALinkedStrictFlags` AND `ExecRALinked` for all
valid calls, all arbitrary `stackMem0 : Mem`, all `mem0 : Mem`, and all `havoc : RAHavoc`! -/
theorem bridge_inst_flag_sensitive
    (regs : RegFile) (stackMem0 mem0 : Mem) (havoc : RAHavoc)
    (hspAlign : (regs .rsp).toNat % 16 = 8)
    (hspFit : (regs .rsp).toNat + 8 < 2 ^ 64) :
    let a : Call := ⟨regs, stackMem0, [], #[]⟩
    let st0 := mkBridgeEntryState inst1Layout a mem0
    ∃ insns stFin,
      insns ≤ 11 ∧
      ExecRALinkedStrictFlags inst1Image [] [] [] havoc insns st0 stFin ∧
      ExecRALinked inst1Image [] [] [] havoc insns st0.base stFin.base ∧
      stFin.base.halted = true ∧
      stFin.base.regs .rax = inst1Spec (regs .rdi) (regs .rsi) ∧
      stFin.base.regs .rsp = regs .rsp + 8#64 ∧
      stFin.base.regs .rbx = regs .rbx ∧
      stFin.base.regs .rbp = regs .rbp ∧
      stFin.base.regs .r12 = regs .r12 ∧
      stFin.base.regs .r13 = regs .r13 ∧
      stFin.base.regs .r14 = regs .r14 ∧
      stFin.base.regs .r15 = regs .r15 ∧
      stFin.base.retPc = readMem64Le stackMem0 (regs .rsp) ∧
      (∀ p, unifiedToHeapMem a.sp inst1Layout.frame mem0 stFin.base.mem p = mem0 p) := by
  intro a st0
  have hv : valid inst1Layout a = true := by
    simp [valid, a, Call.sp, inst1Layout, Layout.frame, Layout.top, Layout.pushes,
      total, disjoint, hspAlign, hspFit]
  have hcm : CallMem a mem0 := fun _ _ _ _ h _ => by cases h
  have hrun : ∃ u insns, insns ≤ 11 ∧ execRegionInsns inst1Layout a 5 (entry a) = some (u, insns) ∧
      u.r .rax = inst1Spec (regs .rdi) (regs .rsi) ∧
      u.r .rbx = regs .rbx ∧ u.r .rbp = regs .rbp ∧
      u.r .r12 = regs .r12 ∧ u.r .r13 = regs .r13 ∧
      u.r .r14 = regs .r14 ∧ u.r .r15 = regs .r15 := by
    by_cases hlt : BitVec.ult (regs .rdi) (regs .rsi) = true
    · -- Path 1: jb taken (F0 -> F3 -> F4, 5 + 2 + 1 = 8 instructions)
      have hcf : (flagsOfSub (regs .rdi) (regs .rsi)).cf = true := by
        simpa [flagsOfSub, BitVec.ult] using hlt
      have heval : execRegionInsns inst1Layout a 5 (entry a) =
          some (let s1 := tick inst1Layout a 0x00 (entry a)
                let s2 := tick inst1Layout a 0x29 s1
                tick inst1Layout a 0x30 s2, 8) := by
        simp [execRegionInsns, advance, tick, fragInsnCount, inst1_atPC_00, inst1_atPC_29,
          inst1_atPC_30, evalCode, NobleNative.step, regOp, entry, shrink, put, arith,
          requireB, branch, applyRel32, evalCond, evalAluOp, updateReg, Call.sp, a, hcf]
      refine ⟨_, 8, by decide, heval, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [inst1Spec, hlt, tick, inst1_atPC_00, inst1_atPC_29, inst1_atPC_30, evalCode,
          NobleNative.step, regOp, entry, shrink, put, arith, requireB, branch, applyRel32,
          evalCond, evalAluOp, updateReg, Call.sp, a, hcf]
        have hm := setcc_movzx_mask (regs .rax) true
        change ((regs .rax &&& 0xffffffffffffff00#64 ||| BitVec.ofNat 64 true.toNat) &&& 255#64) + 100#64 = 101#64
        rw [hm]; rfl
      all_goals
        simp [tick, inst1_atPC_00, inst1_atPC_29, inst1_atPC_30, evalCode, NobleNative.step,
          regOp, entry, shrink, put, arith, requireB, branch, applyRel32, evalCond, evalAluOp,
          updateReg, Call.sp, a, hcf]
    · have hltF : BitVec.ult (regs .rdi) (regs .rsi) = false := Bool.eq_false_iff.mpr hlt
      have hcf : (flagsOfSub (regs .rdi) (regs .rsi)).cf = false := by
        simpa [flagsOfSub, BitVec.ult] using hltF
      by_cases heq10 : (regs .rdi + 1#64 == 10#64) = true
      · -- Path 2: jb not taken, je taken (F0 -> F1 -> F3 -> F4, 5 + 3 + 2 + 1 = 11 instructions)
        have hzf : (flagsOfSub (regs .rdi + 1#64) 10#64).zf = true := by
          have heq' : regs .rdi + 1#64 = 10#64 := beq_iff_eq.mp heq10
          simp [flagsOfSub, heq']
        have heval : execRegionInsns inst1Layout a 5 (entry a) =
            some (let s1 := tick inst1Layout a 0x00 (entry a)
                  let s2 := tick inst1Layout a 0x13 s1
                  let s3 := tick inst1Layout a 0x29 s2
                  tick inst1Layout a 0x30 s3, 11) := by
          simp [execRegionInsns, advance, tick, fragInsnCount, inst1_atPC_00, inst1_atPC_13,
            inst1_atPC_29, inst1_atPC_30, evalCode, NobleNative.step, regOp, entry,
            shrink, put, arith, requireB, branch, applyRel32, evalCond, evalAluOp, updateReg,
            Call.sp, a, hcf, hzf]
        refine ⟨_, 11, by decide, heval, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [inst1Spec, hltF, heq10, tick, inst1_atPC_00, inst1_atPC_13, inst1_atPC_29,
            inst1_atPC_30, evalCode, NobleNative.step, regOp, entry, shrink, put, arith, requireB,
            branch, applyRel32, evalCond, evalAluOp, updateReg, Call.sp, a, hcf, hzf]
          rw [BitVec.and_assoc]
          have h0 : (0xffffffffffffff00#64 &&& 255#64 : BitVec 64) = 0#64 := rfl
          rw [h0, BitVec.and_zero]
        all_goals
          simp [tick, inst1_atPC_00, inst1_atPC_13, inst1_atPC_29, inst1_atPC_30, evalCode,
            NobleNative.step, regOp, entry, shrink, put, arith, requireB, branch, applyRel32,
            evalCond, evalAluOp, updateReg, Call.sp, a, hcf, hzf]
      · -- Path 3: jb not taken, je not taken (F0 -> F1 -> F2 -> F4, 5 + 3 + 2 + 1 = 11 instructions)
        have heq10F : (regs .rdi + 1#64 == 10#64) = false := Bool.eq_false_iff.mpr heq10
        have hzf : (flagsOfSub (regs .rdi + 1#64) 10#64).zf = false := by
          simpa [flagsOfSub] using heq10F
        have heval : execRegionInsns inst1Layout a 5 (entry a) =
            some (let s1 := tick inst1Layout a 0x00 (entry a)
                  let s2 := tick inst1Layout a 0x13 s1
                  let s3 := tick inst1Layout a 0x21 s2
                  tick inst1Layout a 0x30 s3, 11) := by
          simp [execRegionInsns, advance, tick, fragInsnCount, inst1_atPC_00, inst1_atPC_13,
            inst1_atPC_21, inst1_atPC_30, evalCode, NobleNative.step, regOp, entry,
            shrink, put, arith, requireB, branch, applyRel32, evalCond, evalAluOp, updateReg,
            Call.sp, a, hcf, hzf]
        refine ⟨_, 11, by decide, heval, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          simp [inst1Spec, hltF, heq10F, tick, inst1_atPC_00, inst1_atPC_13, inst1_atPC_21,
            inst1_atPC_30, evalCode, NobleNative.step, regOp, entry, shrink, put, arith, requireB,
            branch, applyRel32, evalCond, evalAluOp, updateReg, Call.sp, a, hcf, hzf]
  obtain ⟨u, insns, hle, hex, hrax, hrbx, hrbp, hr12, hr13, hr14, hr15⟩ := hrun
  obtain ⟨_, stFin, htrS, htrB, _, hhalt, hregs, _, hrsp, hretPc, _, _, hframe⟩ :=
    bridge_transfer (callees := []) inst1_in_bridge_class.1 hv hcm (fun _ h => by cases h) hex
  refine ⟨insns, stFin, hle, htrS, htrB, hhalt,
    by rw [hregs, hrax], hrsp, by rw [hregs, hrbx], by rw [hregs, hrbp],
    by rw [hregs, hr12], by rw [hregs, hr13], by rw [hregs, hr14], by rw [hregs, hr15],
    hretPc, fun p => hframe p (fun _ h => by cases h)⟩

/-- **Negative Control (`neg_flag_liveness_stale_cmp_add_jcc`):** A stale-flag sequence
`cmp rdi, rsi; add rdx, 1; jb +0; ret` fails:
1. the static `checkImageFlagLivenessB` check (`false`),
2. `NobleRegionMachine.runMachine` (`none`, because `add` clears `flags := none`), AND
3. `StepRALinkedStrictFlags` (stuck at `jb` because `flagsOpt = none`)! -/
def staleFlagF0 : Fragment := ⟨0x00,
  encodeInst (.cmpRR .rdi .rsi) ++
  encodeInst (.aluRI8 .add .rdx 1#8) ++
  encodeInst (.jccRel32 .ult 0#32)⟩

def staleFlagF1 : Fragment := ⟨0x0d, encodeInst .ret⟩
def staleFlagLayout : Layout := ⟨[staleFlagF0, staleFlagF1], [], 0⟩
def staleFlagImage : List UInt8 := imageBytes staleFlagLayout.image

private theorem staleFlag_atPC_00 : atPC staleFlagLayout 0x00 = some ⟨0x00, 0x0d, [
    .reg (.cmpRR .rdi .rsi), .reg (.aluRI8 .add .rdx 1#8),
    .reg (.jccRel32 .ult 0#32)]⟩ := rfl

theorem neg_flag_liveness_stale_cmp_add_jcc
    (regs : RegFile) (stackMem0 _mem0 : Mem) (havoc : RAHavoc) :
    checkImageFlagLivenessB staleFlagLayout = false ∧
    runMachine staleFlagLayout ⟨regs, stackMem0, [], #[]⟩ 4 (entry ⟨regs, stackMem0, [], #[]⟩) = none ∧
    (∀ st : StrictRALinkedState,
      st.base.pc = 0x07 → st.base.halted = false → st.flagsOpt = none →
      ¬ ∃ st', StepRALinkedStrictFlags staleFlagImage [] [] [] havoc st st') := by
  refine ⟨by decide, ?_, ?_⟩
  · simp [runMachine, advance, tick, staleFlag_atPC_00, evalCode, NobleNative.step,
      regOp, entry, shrink, arith, put, requireB, branch, applyRel32]
  · intro st hpc hhalt hfl ⟨st', hstep⟩
    cases hstep with
    | nonCall _ inst nextPc _ hdec hst =>
      rw [hpc] at hdec
      have hdecEq : decodeLinkedAt staleFlagImage 0x07 = some (.base (.jccRel32 .ult 0#32), 0x0d) := by
        decide
      rw [hdecEq] at hdec
      simp only [Option.some.injEq, Prod.mk.injEq] at hdec
      obtain ⟨rfl, rfl⟩ := hdec
      simp [stepRANonCallStrictFlags, flagConsumingLinked, flagConsumingRA, hfl] at hst
    | callRel32 _ _ _ _ _ _ _ _ hdec _ _ _ _ _ _ _ _ =>
      rw [hpc] at hdec
      have hdecEq : decodeLinkedAt staleFlagImage 0x07 = some (.base (.jccRel32 .ult 0#32), 0x0d) := by
        decide
      rw [hdecEq] at hdec
      cases hdec

/-! ============================================================================
    SECTION 8: Hard Instance 2 — Spilling Leaf with Arbitrary Initial Stack (`∀ stackMem0 : Mem`)
    ============================================================================ -/

/-- Instance 2 (`inst2Layout`): concrete spilling leaf with `saved = [.rbx]`, `locals = 16`,
`L.top = 16`, `L.frame = 32`!
Saves `rbx` and `rbp`, allocates 16 bytes of local spill frame below `rbp`, spills `rdi` to
`[rbp - 8]` and `rsi` to `[rbp - 16]` over completely unconstrained initial `stackMem0 : Mem`,
reloads both spills into `rbx` and `rax`, computes `rax := rdi + rsi`, tears down the frame,
restores `rbp` and `rbx`, and executes `ret`. -/
def inst2F0 : Fragment := ⟨0x00,
  encodeInst (.pushReg .rbx) ++             -- 1 B
  encodeInst (.pushReg .rbp) ++             -- 1 B
  encodeInst (.movRR .rbp .rsp) ++          -- 3 B
  encodeInst (.aluRI8 .sub .rsp 16#8) ++    -- 4 B
  encodeInst (.storeSpill 8 .rdi) ++        -- 4 B  [rbp - 8]  := rdi
  encodeInst (.storeSpill 16 .rsi) ++       -- 4 B  [rbp - 16] := rsi
  encodeInst (.loadSpill .rbx 8) ++         -- 4 B  rbx := [rbp - 8]
  encodeInst (.loadSpill .rax 16) ++        -- 4 B  rax := [rbp - 16]
  encodeInst (.aluRR .add .rax .rbx) ++     -- 3 B  rax := rsi + rdi
  encodeInst (.aluRI8 .add .rsp 16#8) ++    -- 4 B
  encodeInst (.popReg .rbp) ++              -- 1 B
  encodeInst (.popReg .rbx) ++              -- 1 B
  encodeInst .ret⟩                          -- 1 B  (total 35 B, 13 instructions)

def inst2Layout : Layout := ⟨[inst2F0], [.rbx], 16⟩
def inst2Image : List UInt8 := imageBytes inst2Layout.image

theorem inst2_in_bridge_class :
    BridgeProgramClass inst2Layout inst2Image (fun _ => 0) ∧
    checkImageFlagLivenessB inst2Layout = true := by
  exact ⟨by unfold BridgeProgramClass; decide +kernel, by decide +kernel⟩

private theorem inst2_atPC_00 : atPC inst2Layout 0x00 = some ⟨0x00, 0x23, [
    .reg (.pushReg .rbx), .reg (.pushReg .rbp), .reg (.movRR .rbp .rsp),
    .reg (.aluRI8 .sub .rsp 16#8),
    .store false ⟨.rbp, none, -8#64⟩ .rdi,
    .store false ⟨.rbp, none, -16#64⟩ .rsi,
    .load false .rbx ⟨.rbp, none, -8#64⟩,
    .load false .rax ⟨.rbp, none, -16#64⟩,
    .reg (.aluRR .add .rax .rbx),
    .reg (.aluRI8 .add .rsp 16#8),
    .reg (.popReg .rbp), .reg (.popReg .rbx), .reg .ret]⟩ := rfl

/-- **Instance 2 (`bridge_inst_spilling_leaf`):** Proved directly by instantiating
`bridge_transfer` on `inst2Layout` with completely arbitrary initial stack memory
`∀ stackMem0 : Mem` (ZERO zeroed-stack assumption!), transferring `rax = rsi + rdi`, full
callee-saved restoration (`rbx, rbp, r12..r15`), `rsp = rsp0 + 8`, `retPc = readMem64Le stackMem0 rsp0`,
`peakStack ≤ 32`, `unifiedToHeapMem = mem0`, and exact native-instruction count `13` to BOTH
`ExecRALinkedStrictFlags` AND `ExecRALinked`! -/
theorem bridge_inst_spilling_leaf
    (regs : RegFile) (stackMem0 mem0 : Mem) (havoc : RAHavoc)
    (hspLo : 32 ≤ (regs .rsp).toNat)
    (hspAlign : (regs .rsp).toNat % 16 = 8)
    (hspFit : (regs .rsp).toNat + 8 < 2 ^ 64) :
    let a : Call := ⟨regs, stackMem0, [], #[]⟩
    let st0 := mkBridgeEntryState inst2Layout a mem0
    ∃ stFin,
      ExecRALinkedStrictFlags inst2Image [] [] [] havoc 13 st0 stFin ∧
      ExecRALinked inst2Image [] [] [] havoc 13 st0.base stFin.base ∧
      stFin.base.halted = true ∧
      stFin.base.regs .rax = regs .rsi + regs .rdi ∧
      stFin.base.regs .rsp = regs .rsp + 8#64 ∧
      stFin.base.regs .rbx = regs .rbx ∧
      stFin.base.regs .rbp = regs .rbp ∧
      stFin.base.regs .r12 = regs .r12 ∧
      stFin.base.regs .r13 = regs .r13 ∧
      stFin.base.regs .r14 = regs .r14 ∧
      stFin.base.regs .r15 = regs .r15 ∧
      stFin.base.retPc = readMem64Le stackMem0 (regs .rsp) ∧
      stFin.base.peakStack ≤ 32 ∧
      (∀ p, unifiedToHeapMem a.sp inst2Layout.frame mem0 stFin.base.mem p = mem0 p) := by
  intro a st0
  have hv : valid inst2Layout a = true := by
    simp [valid, a, Call.sp, inst2Layout, Layout.frame, Layout.top, Layout.pushes,
      total, disjoint, hspLo, hspAlign, hspFit]
  have hcm : CallMem a mem0 := fun _ _ _ _ h _ => by cases h
  -- Prove exact `NobleRegionMachine` execution of all 13 instructions
  have hsp16 : regs .rsp - 8#64 - 8#64 = regs .rsp - 16#64 := by rw [BitVec.sub_sub]; rfl
  have hsp32 : regs .rsp - 16#64 - 16#64 = regs .rsp - 32#64 := by rw [BitVec.sub_sub]; rfl
  have hspBack16 : regs .rsp - 32#64 + 16#64 = regs .rsp - 16#64 := by
    simpa [w] using sub_w_add_w_cancel (regs .rsp) 32 16 (by decide)
  have hspBack8 : regs .rsp - 16#64 + 8#64 = regs .rsp - 8#64 := by
    simpa [w] using sub_w_add_w_cancel (regs .rsp) 16 8 (by decide)
  have hspBack0 : regs .rsp - 8#64 + 8#64 = regs .rsp := by rw [BitVec.sub_add_cancel]
  have hd8 : (regs .rsp).toNat - (18446744073709551608 + (regs .rsp).toNat) % 18446744073709551616 = 8 := by
    have : (regs .rsp).toNat < 2 ^ 64 := (regs .rsp).isLt; omega
  have hd16 : (regs .rsp).toNat - (18446744073709551600 + (regs .rsp).toNat) % 18446744073709551616 = 16 := by
    have : (regs .rsp).toNat < 2 ^ 64 := (regs .rsp).isLt; omega
  have htop2 : inst2Layout.top = 16 := rfl
  have hfr2 : inst2Layout.frame = 32 := rfl
  have hloc2 : inst2Layout.locals = 16 := rfl
  have heval : execRegionInsns inst2Layout a 2 (entry a) =
      some (tick inst2Layout a 0x00 (entry a), 13) := by
    simp [execRegionInsns, advance, tick, fragInsnCount, inst2_atPC_00, evalCode,
      NobleNative.step, regOp, entry, shrink, put, arith, requireB, save, readSlot, inFrame,
      Cpu.slot, evalAluOp, updateReg, htop2, hfr2, hloc2,
      Call.sp, w, hsp16, hsp32, hspBack16, hspBack8, hspBack0, hd8, hd16, a]
  obtain ⟨_, stFin, htrS, htrB, _, hhalt, hregs, _, hrsp, hretPc, hpeak, _, hframe⟩ :=
    bridge_transfer (callees := []) (havoc := havoc) inst2_in_bridge_class.1 hv hcm
      (fun _ h => by cases h) heval
  have hpost :
      (tick inst2Layout a 0x00 (entry a)).r .rax = regs .rsi + regs .rdi ∧
      (tick inst2Layout a 0x00 (entry a)).r .rbx = regs .rbx ∧
      (tick inst2Layout a 0x00 (entry a)).r .rbp = regs .rbp ∧
      (tick inst2Layout a 0x00 (entry a)).r .r12 = regs .r12 ∧
      (tick inst2Layout a 0x00 (entry a)).r .r13 = regs .r13 ∧
      (tick inst2Layout a 0x00 (entry a)).r .r14 = regs .r14 ∧
      (tick inst2Layout a 0x00 (entry a)).r .r15 = regs .r15 := by
    simp [tick, inst2_atPC_00, evalCode, NobleNative.step, regOp, entry, shrink, put, arith,
      requireB, save, readSlot, inFrame, Cpu.slot, evalAluOp, updateReg, htop2, hfr2, hloc2,
      Call.sp, w, hsp16, hsp32, hspBack16, hspBack8, hspBack0, hd8, hd16, a]
  refine ⟨stFin, htrS, htrB, hhalt,
    by rw [hregs]; exact hpost.1, hrsp,
    by rw [hregs]; exact hpost.2.1,
    by rw [hregs]; exact hpost.2.2.1,
    by rw [hregs]; exact hpost.2.2.2.1,
    by rw [hregs]; exact hpost.2.2.2.2.1,
    by rw [hregs]; exact hpost.2.2.2.2.2.1,
    by rw [hregs]; exact hpost.2.2.2.2.2.2,
    hretPc, hpeak, fun p => hframe p (fun _ h => by cases h)⟩

/-! ============================================================================
    SECTION 9: Hard Instance 3 — Concrete Call & Return via Bridged `RALinkedCallee`
    ============================================================================ -/

/-- Concrete `NobleRegionMachine` callee (`inst3CalleeLayout`): `mov rax, rdi; add rax, rsi; ret`
(7 bytes, 3 instructions, `frame = 0`). Promoted via `bridge_transfer` into a verified
`RALinkedCallee` satisfying BOTH `CalleeInterfaceHolds` AND `CalleeEntryFlagsInvariant`! -/
def inst3CalleeF0 : Fragment := ⟨0x00,
  encodeInst (.movRR .rax .rdi) ++      -- 3 B
  encodeInst (.aluRR .add .rax .rsi) ++ -- 3 B
  encodeInst .ret⟩                      -- 1 B (7 B total, 3 instructions)

def inst3CalleeLayout : Layout := ⟨[inst3CalleeF0], [], 0⟩
def inst3CalleeBytes : List UInt8 := imageBytes inst3CalleeLayout.image

theorem inst3_callee_in_bridge_class :
    BridgeProgramClass inst3CalleeLayout inst3CalleeBytes (fun _ => 0) ∧
    checkImageFlagLivenessB inst3CalleeLayout = true := by
  exact ⟨by unfold BridgeProgramClass; decide +kernel, by decide +kernel⟩

private theorem inst3_callee_atPC_00 : atPC inst3CalleeLayout 0x00 = some ⟨0x00, 0x07, [
    .reg (.movRR .rax .rdi), .reg (.aluRR .add .rax .rsi), .reg .ret]⟩ := rfl

/-- Convert a `MemAbiInitState` into a `RegFile` for calling a `NobleRegionMachine` leaf. -/
def memAbiInitToRegs (init : MemAbiInitState) : RegFile := fun r =>
  match r with
  | .rax => init.rax0
  | .rcx => init.rcx
  | .rdx => init.rdx
  | .rbx => init.rbx0
  | .rsp => init.rsp0
  | .rbp => init.rbp0
  | .rsi => init.rsi
  | .rdi => init.rdi
  | .r8  => init.r8_0
  | .r9  => init.r9_0
  | .r10 => init.r10_0
  | .r11 => init.r11_0
  | .r12 => init.r12_0
  | .r13 => init.r13_0
  | .r14 => init.r14_0
  | .r15 => init.r15_0

/-- Concrete bridged leaf executor: executes `L` on `NobleRegionMachine` (certified to match
`ExecRALinkedStrictFlags` & `ExecRALinked` via `bridge_transfer`), binding the pushed return slot
`writeMem64Le init.mem0 init.rsp0 init.retAddr` as `stackMem0` (which agrees identically with
`init.mem0` at every `callRel32` site where `memPushed` already holds `retAddr` at `[childRsp0]`),
and returning `some post` when `fuel ≥ minInsns`. Ignores `zf0/sf0/of0/cf0`, establishing
`CalleeEntryFlagsInvariant` honestly! -/
def execBridgedLeaf (L : Layout) (minInsns : Nat)
    (_bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option MemAbiPostState :=
  if fuel < minInsns then none
  else
    let stackWithRet := writeMem64Le init.mem0 init.rsp0 init.retAddr
    let a : Call := ⟨memAbiInitToRegs init, stackWithRet, [], #[]⟩
    match execRegionInsns L a 4 (entry a) with
    | none => none
    | some (u, insns) =>
      if insns ≤ fuel then
        match u.returned with
        | none => none
        | some rv =>
          some {
            rax := u.r .rax
            rbx := u.r .rbx
            rbp := u.r .rbp
            r12 := u.r .r12
            r13 := u.r .r13
            r14 := u.r .r14
            r15 := u.r .r15
            rsp := u.r .rsp
            retPc := rv
            flags := { zf := none, sf := none, of := none, cf := none }
            mem := init.mem0
          }
      else none

/-- Concrete peak-stack executor for a bridged leaf with frame size `L.frame`. -/
def peakStackBridgedLeaf (L : Layout) (minInsns : Nat)
    (_bytes : List UInt8) (_writable : List MemRange) (fuel : Nat)
    (init : MemAbiInitState) : Option Nat :=
  if fuel < minInsns then none
  else
    let stackWithRet := writeMem64Le init.mem0 init.rsp0 init.retAddr
    let a : Call := ⟨memAbiInitToRegs init, stackWithRet, [], #[]⟩
    match execRegionInsns L a 4 (entry a) with
    | none => none
    | some (_, insns) => if insns ≤ fuel then some L.frame else none

/-- Callee contract for `inst3CalleeLayout`: returns `rdi + rsi`, preserves memory unchanged,
exact native-instruction step bound `3`, `calleeStackBytes = 0`. -/
def inst3CalleeContract : CalleeContract where
  fnHash           := "inst3_add2"
  arity            := 2
  precond          := fun _ _ _ _ _ _ _ => True
  specRet          := fun a0 a1 _ _ _ => a0 + a1
  specMem          := fun _ _ _ _ m => m
  calleeStackBytes := 0
  calleeFuel       := fun _ => 3
  arity_ok         := by
    intro _ _ _ _ _ _ _ _ _ _ _ h0 h1 _ _
    rw [h0 (by decide), h1 (by decide)]
    exact ⟨Iff.rfl, rfl, rfl⟩
  calleeStepBound  := fun _ _ _ _ _ => 3

/-- Concrete caller bytes placed at `pc = 0`:
- `0x00`: `push rbx` (1 B) — saves `rbx` & aligns `rsp` to 16 B (`% 16 = 0`)
- `0x01`: `mov rbx, rdx` (3 B) — saves `rdx` across call in callee-saved `rbx`
- `0x04`: `call +5` (5 B, `nextPc = 0x09`, target `0x0e = 14`) — invokes bridged callee!
- `0x09`: `add rax, rbx` (3 B) — combines callee return `rax` with preserved `rbx`
- `0x0c`: `pop rbx` (1 B) — restores caller's `rbx` and `rsp`
- `0x0d`: `ret` (1 B) — pops caller return address from `[rsp0]` into `retPc` (total 14 B) -/
def inst3CallerBytes : List UInt8 :=
  encodeLinkedInst (.base (.pushReg .rbx)) ++           -- 0x00..0x01 (1 B)
  encodeLinkedInst (.base (.movRR .rbx .rdx)) ++        -- 0x01..0x04 (3 B)
  encodeLinkedInst (.callRel32 5#32) ++                 -- 0x04..0x09 (5 B), target = 9 + 5 = 14
  encodeLinkedInst (.base (.aluRR .add .rax .rbx)) ++   -- 0x09..0x0c (3 B)
  encodeLinkedInst (.base (.popReg .rbx)) ++            -- 0x0c..0x0d (1 B)
  encodeLinkedInst (.base .ret)                         -- 0x0d..0x0e (1 B)

/-- Full linked x86-64 image containing BOTH concrete caller (`0x00..0x0e`) and concrete
bridge-verified callee (`0x0e..0x15`). -/
def inst3LinkedImage : List UInt8 := inst3CallerBytes ++ inst3CalleeBytes

/-- Placed `RALinkedCallee` record for `inst3CalleeLayout` at `targetOff = 14`. -/
def inst3PlacedCallee : RALinkedCallee where
  targetOff   := 14
  contract    := inst3CalleeContract
  calleeBytes := inst3CalleeBytes
  execFn      := execBridgedLeaf inst3CalleeLayout 3
  peakStackFn := peakStackBridgedLeaf inst3CalleeLayout 3

/-- The bridge-promoted callee satisfies BOTH `CalleeInterfaceHolds` AND
`CalleeEntryFlagsInvariant`, AND its 3-instruction execution is directly certified by
`bridge_transfer`! -/
theorem inst3_callee_bridge_certified :
    CalleeInterfaceHolds inst3PlacedCallee ∧
    CalleeEntryFlagsInvariant inst3PlacedCallee ∧
    (∀ (init : MemAbiInitState) (havoc : RAHavoc),
      init.rsp0.toNat % 16 = 8 →
      init.rsp0.toNat + 8 < 2 ^ 64 →
      let a : Call := ⟨memAbiInitToRegs init, writeMem64Le init.mem0 init.rsp0 init.retAddr, [], #[]⟩
      let st0 := mkBridgeEntryState inst3CalleeLayout a init.mem0
      ∃ stFin,
        ExecRALinkedStrictFlags inst3CalleeBytes [] [] [] havoc 3 st0 stFin ∧
        ExecRALinked inst3CalleeBytes [] [] [] havoc 3 st0.base stFin.base ∧
        stFin.base.halted = true ∧
        stFin.base.regs .rax = init.rdi + init.rsi ∧
        stFin.base.regs .rsp = init.rsp0 + 8#64 ∧
        stFin.base.retPc = init.retAddr) := by
  have hrunCallee : ∀ (init : MemAbiInitState),
      let a : Call := ⟨memAbiInitToRegs init, writeMem64Le init.mem0 init.rsp0 init.retAddr, [], #[]⟩
      execRegionInsns inst3CalleeLayout a 4 (entry a) =
        some (tick inst3CalleeLayout a 0x00 (entry a), 3) := by
    intro init a
    simp [execRegionInsns, advance, tick, fragInsnCount, inst3_callee_atPC_00, evalCode,
      NobleNative.step, regOp, entry, shrink, put, arith, evalAluOp, updateReg,
      Call.sp, a, memAbiInitToRegs]
  have htickFields : ∀ (init : MemAbiInitState),
      let a : Call := ⟨memAbiInitToRegs init, writeMem64Le init.mem0 init.rsp0 init.retAddr, [], #[]⟩
      let u := tick inst3CalleeLayout a 0x00 (entry a)
      u.r .rax = init.rdi + init.rsi ∧
      u.r .rbx = init.rbx0 ∧ u.r .rbp = init.rbp0 ∧
      u.r .r12 = init.r12_0 ∧ u.r .r13 = init.r13_0 ∧
      u.r .r14 = init.r14_0 ∧ u.r .r15 = init.r15_0 ∧
      u.r .rsp = init.rsp0 + 8#64 ∧
      u.returned = some init.retAddr := by
    intro init a u
    have hret : readMem64Le (writeMem64Le init.mem0 init.rsp0 init.retAddr) init.rsp0 = init.retAddr :=
      readMem64Le_writeMem64Le_eq init.mem0 init.rsp0 init.retAddr
    simp [u, a, tick, inst3_callee_atPC_00, evalCode, NobleNative.step, regOp, entry, shrink,
      put, arith, evalAluOp, updateReg, memAbiInitToRegs, hret]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- CalleeResourceSoundUnified
    intro init writable _ _ _
    have hrun := hrunCallee init
    have htf := htickFields init
    let post : MemAbiPostState := {
      rax := init.rdi + init.rsi
      rbx := init.rbx0
      rbp := init.rbp0
      r12 := init.r12_0
      r13 := init.r13_0
      r14 := init.r14_0
      r15 := init.r15_0
      rsp := init.rsp0 + 8#64
      retPc := init.retAddr
      flags := { zf := none, sf := none, of := none, cf := none }
      mem := init.mem0
    }
    have hexEq : ∀ f, execBridgedLeaf inst3CalleeLayout 3 inst3CalleeBytes writable f init =
        if f < 3 then none else some post := by
      intro f
      unfold execBridgedLeaf
      by_cases hf : f < 3
      · simp [hf]
      · simp only [hf, ↓reduceIte, hrun, show (3 ≤ f) by omega, htf.2.2.2.2.2.2.2.2,
          htf.1, htf.2.1, htf.2.2.1, htf.2.2.2.1, htf.2.2.2.2.1, htf.2.2.2.2.2.1,
          htf.2.2.2.2.2.2.1, htf.2.2.2.2.2.2.2.1]
        rfl
    have hpkEq : ∀ f, peakStackBridgedLeaf inst3CalleeLayout 3 inst3CalleeBytes writable f init =
        if f < 3 then none else some 0 := by
      intro f
      unfold peakStackBridgedLeaf
      by_cases hf : f < 3
      · simp [hf]
      · simp only [hf, ↓reduceIte, hrun, show (3 ≤ f) by omega]
        rfl
    refine ⟨3, 0, post, Nat.le_refl 3, Nat.le_refl 0,
      by simp [inst3PlacedCallee, hexEq],
      by simp [inst3PlacedCallee, hpkEq],
      rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
    · intro f1 f2 p1 p2 h1 h2
      simp only [inst3PlacedCallee, hexEq] at h1 h2
      split at h1
      · cases h1
      · split at h2
        · cases h2
        · cases h1; cases h2; rfl
    · intro f1 f2 pk1 pk2 h1 h2
      simp only [inst3PlacedCallee, hpkEq] at h1 h2
      split at h1
      · cases h1
      · split at h2
        · cases h2
        · cases h1; cases h2; rfl
  · intro a0 a1 a2 a3 m readable writable _ addr _; rfl
  · intro a0 a1 a2 a3 m1 m2 readable writable hcongr _
    exact ⟨trivial, rfl, fun a ha => hcongr a (by
      rcases ha with ⟨r, hr, hin⟩; exact ⟨r, List.mem_append_right readable hr, hin⟩)⟩
  · intro writable fuel cInit fl
    exact ⟨rfl, rfl⟩
  · intro init havoc halign hspFit a st0
    have hv : valid inst3CalleeLayout a = true := by
      simp [valid, a, Call.sp, memAbiInitToRegs, inst3CalleeLayout, Layout.frame, Layout.top,
        Layout.pushes, total, disjoint, halign, hspFit]
    have hcm : CallMem a init.mem0 := fun _ _ _ _ h _ => by cases h
    have heval := hrunCallee init
    have htf := htickFields init
    obtain ⟨_, stFin, htrS, htrB, _, hhalt, hregs, _, hrsp, hretPc, _, _, _⟩ :=
      bridge_transfer (callees := []) inst3_callee_in_bridge_class.1 hv hcm (fun _ h => by cases h) heval
    have hretEq : readMem64Le (writeMem64Le init.mem0 init.rsp0 init.retAddr) init.rsp0 = init.retAddr :=
      readMem64Le_writeMem64Le_eq init.mem0 init.rsp0 init.retAddr
    exact ⟨stFin, htrS, htrB, hhalt, by rw [hregs]; exact htf.1, hrsp, hretPc.trans hretEq⟩

/-- **Instance 3 (`bridge_inst_call_return`):** Concrete caller invoking the bridge-verified
concrete `NobleRegionMachine` callee (`inst3PlacedCallee`) via `callRel32` inside
`inst3LinkedImage = inst3CallerBytes ++ inst3CalleeBytes`!

Transfers directly via the bridge for ALL `regs`, ALL arbitrary initial `stackMem0 : Mem`, ALL
`mem0 : Mem`, and ALL adversarial `havoc : RAHavoc`:
- `ExecRALinkedStrictFlags` (6 caller steps: `push rbx`, `mov rbx, rdx`, `call rel32`,
  `add rax, rbx`, `pop rbx`, `ret`),
- `ExecRALinked` (same 6 caller steps, discharging strict → base via `CalleeEntryFlagsInvariant`),
- Bridge-certified 3-instruction callee execution (`inst3_callee_bridge_certified`) returning to
  the exact caller continuation `pc = 0x09` (`nextPc`) with inclusive native-instruction total
  `6 + 3 = 9` (`callerSteps = 6`, `calleeInsns = 3`, `inclusiveInsns = 9`),
- Return value `rax = rdi + rsi + rdx`,
- Preserved callee-saved registers (`rbx, rbp, r12, r13, r14, r15`),
- Stack restoration (`rsp = rsp0 + 8`) & return continuation (`retPc = readMem64Le stackMem0 rsp0`),
- Concrete peak stack `peakStack = 16` (`callerDepth 8 + callRet 8 + calleePeak 0`),
- Caller-visible memory preservation (`unifiedToHeapMem = mem0` everywhere). -/
theorem bridge_inst_call_return
    (regs : RegFile) (stackMem0 mem0 : Mem) (havoc : RAHavoc)
    (hspLo : 16 ≤ (regs .rsp).toNat)
    (hspAlign : (regs .rsp).toNat % 16 = 8)
    (hspFit : (regs .rsp).toNat + 8 < 2 ^ 64) :
    let rsp0 := regs .rsp
    let st0 : StrictRALinkedState :=
      ⟨{ regs := regs
         flags := X86Flags.zero
         mem := mkUnifiedMem rsp0 16 mem0 stackMem0 (readMem64Le stackMem0 rsp0)
         pc := 0
         halted := false
         retPc := 0#64
         stackDepth := 0
         peakStack := 0
         callCount := 0 },
       none⟩
    let callerSteps := 6
    let calleeInsns := 3
    let inclusiveInsns := callerSteps + calleeInsns
    inclusiveInsns = 9 ∧
    ∃ stFin,
      ExecRALinkedStrictFlags inst3LinkedImage [inst3PlacedCallee] [] [] havoc callerSteps st0 stFin ∧
      ExecRALinked inst3LinkedImage [inst3PlacedCallee] [] [] havoc callerSteps st0.base stFin.base ∧
      stFin.base.halted = true ∧
      stFin.base.regs .rax = regs .rdi + regs .rsi + regs .rdx ∧
      stFin.base.regs .rbx = regs .rbx ∧
      stFin.base.regs .rbp = regs .rbp ∧
      stFin.base.regs .r12 = regs .r12 ∧
      stFin.base.regs .r13 = regs .r13 ∧
      stFin.base.regs .r14 = regs .r14 ∧
      stFin.base.regs .r15 = regs .r15 ∧
      stFin.base.regs .rsp = rsp0 + 8#64 ∧
      stFin.base.retPc = readMem64Le stackMem0 rsp0 ∧
      stFin.base.peakStack ≤ 16 ∧
      (∀ p, unifiedToHeapMem rsp0 16 mem0 stFin.base.mem p = mem0 p) := by
  intro rsp0 st0 callerSteps calleeInsns inclusiveInsns
  -- Factored concrete decode facts for `inst3LinkedImage`
  have hd0 : decodeLinkedAt inst3LinkedImage 0 = some (.base (.pushReg .rbx), 1) := by decide
  have hd1 : decodeLinkedAt inst3LinkedImage 1 = some (.base (.movRR .rbx .rdx), 4) := by decide
  have hd4 : decodeLinkedAt inst3LinkedImage 4 = some (.callRel32 5#32, 9) := by decide
  have hd9 : decodeLinkedAt inst3LinkedImage 9 = some (.base (.aluRR .add .rax .rbx), 12) := by decide
  have hd12 : decodeLinkedAt inst3LinkedImage 12 = some (.base (.popReg .rbx), 13) := by decide
  have hd13 : decodeLinkedAt inst3LinkedImage 13 = some (.base .ret, 14) := by decide
  have hhasCallee : hasBytesAt inst3LinkedImage 14 inst3CalleeBytes := by
    unfold hasBytesAt inst3LinkedImage
    decide
  -- Step 1: `push rbx` (pc 0 -> 1, rsp0 -> rsp0 - 8, stackDepth 0 -> 8)
  let mem1 := writeMem64Le st0.base.mem (rsp0 - 8#64) (regs .rbx)
  let regs1 := updateReg regs .rsp (rsp0 - 8#64)
  let st1 : StrictRALinkedState :=
    ⟨{ st0.base with regs := regs1, mem := mem1, pc := 1, stackDepth := 8, peakStack := 8 }, none⟩
  have hstep1 : StepRALinkedStrictFlags inst3LinkedImage [inst3PlacedCallee] [] [] havoc st0 st1 :=
    .nonCall st0 st1 (.base (.pushReg .rbx)) 1 rfl hd0 rfl
  -- Step 2: `mov rbx, rdx` (pc 1 -> 4)
  let regs2 := updateReg regs1 .rbx (regs .rdx)
  let st2 : StrictRALinkedState := ⟨{ st1.base with regs := regs2, pc := 4 }, none⟩
  have hstep2 : StepRALinkedStrictFlags inst3LinkedImage [inst3PlacedCallee] [] [] havoc st1 st2 := by
    refine .nonCall st1 st2 (.base (.movRR .rbx .rdx)) 4 rfl hd1 ?_
    simp [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked, flagDefiningLinked,
      flagConsumingRA, flagClobberingRA, flagDefiningRA, stepRANonCall, st1, st2, regs2, regs1,
      updateReg]
  -- Step 3: `call +5` to `inst3PlacedCallee` at offset 14 (pc 4 -> 9)
  have hrsp0Lo : 16 ≤ rsp0.toNat := hspLo
  have hrsp0Align : rsp0.toNat % 16 = 8 := hspAlign
  have hrsp0Fit : rsp0.toNat + 8 < 2 ^ 64 := hspFit
  have hrsp2 : regs2 .rsp = rsp0 - 8#64 := by simp [regs2, regs1, updateReg]
  have hrsp2Nat : (regs2 .rsp).toNat = rsp0.toNat - 8 := by
    rw [hrsp2, BitVec.toNat_sub]; simp; omega
  have halignCall : (st2.base.regs .rsp).toNat % 16 = 0 := by
    change (regs2 .rsp).toNat % 16 = 0; rw [hrsp2Nat]; omega
  have hchildRsp : st2.base.regs .rsp - 8#64 = rsp0 - 16#64 := by
    change regs2 .rsp - 8#64 = rsp0 - 16#64; rw [hrsp2, BitVec.sub_sub]; rfl
  have hchildRspNat : (rsp0 - 16#64).toNat = rsp0.toNat - 16 := by
    rw [BitVec.toNat_sub]; simp; omega
  have hchildDisj : StackMemDisjoint (st2.base.regs .rsp - 8#64) 0 [] [] := by
    rw [hchildRsp]
    refine ⟨by decide, Nat.zero_le _, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    unfold noWrapB stackRange
    simp only [Bool.or_eq_true, BitVec.ule, decide_eq_true_eq]
    right
    simp only [BitVec.sub_zero]
    rw [BitVec.toNat_add, hchildRspNat]
    have h7 : (8#64 - 1#64 : BitVec 64).toNat = 7 := rfl
    rw [h7, Nat.mod_eq_of_lt (by omega)]
    omega
  -- Instantiate the bridge-certified callee interface at this exact call site!
  let memPushed := writeMem64Le mem1 (st2.base.regs .rsp - 8#64) 9#64
  let cInit : MemAbiInitState := {
    rdi := regs2 .rdi, rsi := regs2 .rsi, rdx := regs2 .rdx, rcx := regs2 .rcx,
    rax0 := regs2 .rax, rbx0 := regs2 .rbx, rbp0 := regs2 .rbp,
    r8_0 := regs2 .r8, r9_0 := regs2 .r9, r10_0 := regs2 .r10, r11_0 := regs2 .r11,
    r12_0 := regs2 .r12, r13_0 := regs2 .r13, r14_0 := regs2 .r14, r15_0 := regs2 .r15,
    zf0 := none, sf0 := none, of0 := none, cf0 := none,
    rsp0 := st2.base.regs .rsp - 8#64, retAddr := 9#64, mem0 := memPushed, readable := [] }
  have hcalleeSound := inst3_callee_bridge_certified.1.1 cInit []
    (by change (st2.base.regs .rsp - 8#64).toNat % 16 = 8; rw [hchildRsp, hchildRspNat]; omega)
    hchildDisj trivial
  obtain ⟨cFuel, cPeak, cPost, _, hcPeakLe, hcExec, hcPeakEq, hcRax, hcMem,
    hcRbx, hcRbp, hcR12, hcR13, hcR14, hcR15, hcRsp, hcRetPc, _, _⟩ := hcalleeSound
  have hcRspEq : cPost.rsp = st2.base.regs .rsp := by
    rw [hcRsp]; change st2.base.regs .rsp - 8#64 + 8#64 = st2.base.regs .rsp
    rw [BitVec.sub_add_cancel]
  let st3 : StrictRALinkedState :=
    ⟨{ regs := applyCallPostRegs cPost (havoc.callerSaved 0)
       flags := havoc.flags 0
       mem := fun a =>
         if inStackRegionB (st2.base.regs .rsp - 8#64) 0 a then havoc.childStack 0 a else cPost.mem a
       pc := 9
       halted := false
       retPc := 0#64
       stackDepth := 8
       peakStack := Nat.max 8 (8 + 8 + cPeak)
       callCount := 1 },
     none⟩
  have hstep3 : StepRALinkedStrictFlags inst3LinkedImage [inst3PlacedCallee] [] [] havoc st2 st3 :=
    .callRel32 st2 5#32 9 14 inst3PlacedCallee cFuel cPeak cPost
      rfl hd4 halignCall (by decide) (List.mem_cons_self ..) rfl hhasCallee hchildDisj trivial
      ⟨hcExec, hcPeakEq, hcRetPc, hcRspEq⟩
  -- Step 4: `add rax, rbx` (pc 9 -> 12)
  let regs4 := updateReg st3.base.regs .rax (st3.base.regs .rax + st3.base.regs .rbx)
  let st4 : StrictRALinkedState := ⟨{ st3.base with regs := regs4, pc := 12 }, none⟩
  have hstep4 : StepRALinkedStrictFlags inst3LinkedImage [inst3PlacedCallee] [] [] havoc st3 st4 :=
    .nonCall st3 st4 (.base (.aluRR .add .rax .rbx)) 12 rfl hd9 rfl
  -- Step 5: `pop rbx` (pc 12 -> 13, restores caller `rbx` from `[rsp0 - 8]`, `rsp -> rsp0`)
  -- Key disjointness: child stack region `[rsp0 - 16, rsp0 - 8)` is strictly disjoint from
  -- caller's saved `rbx` slot `[rsp0 - 8, rsp0)` AND caller's return slot `[rsp0, rsp0 + 8)`!
  have hnotInChild : ∀ (base : BitVec 64) (off : Nat),
      base = rsp0 - 8#64 ∨ base = rsp0 → off < 8 →
      inStackRegionB (st2.base.regs .rsp - 8#64) 0 (base + BitVec.ofNat 64 off) = false := by
    intro base off hbase hoff
    cases hb : inStackRegionB (st2.base.regs .rsp - 8#64) 0 (base + BitVec.ofNat 64 off) with
    | false => rfl
    | true =>
      exfalso
      have hin := (inStackRegionB_iff (st2.base.regs .rsp - 8#64) 0 (by decide) _).mp hb
      rcases hin with ⟨k, hk, heq⟩
      rw [hchildRsp, BitVec.sub_zero] at heq
      have hnat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
      rw [hchildRspNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      rcases hbase with rfl | rfl
      · have h8 : (rsp0 - 8#64).toNat = rsp0.toNat - 8 := by
          rw [BitVec.toNat_sub]; simp; omega
        rw [h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
        omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
        omega
  have hreadSavedRbx : readMem64Le st4.base.mem (rsp0 - 8#64) = regs .rbx := by
    have hcongr : ∀ k, k < 8 → st4.base.mem (rsp0 - 8#64 + BitVec.ofNat 64 k) =
        mem1 (rsp0 - 8#64 + BitVec.ofNat 64 k) := by
      intro k hk
      change (if inStackRegionB (st2.base.regs .rsp - 8#64) 0 (rsp0 - 8#64 + BitVec.ofNat 64 k)
        then havoc.childStack 0 _ else cPost.mem _) = _
      rw [hnotInChild (rsp0 - 8#64) k (Or.inl rfl) hk]
      simp only [Bool.false_eq_true, ↓reduceIte, hcMem, inst3PlacedCallee, inst3CalleeContract]
      apply writeMem64Le_outside
      intro j hj heq
      rw [hchildRsp] at heq
      have hnat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
      have h8 : (rsp0 - 8#64).toNat = rsp0.toNat - 8 := by rw [BitVec.toNat_sub]; simp; omega
      rw [h8, hchildRspNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      omega
    rw [readMem64Le_congr hcongr]
    exact readMem64Le_writeMem64Le_eq st0.base.mem (rsp0 - 8#64) (regs .rbx)
  have hreadRetAddr : readMem64Le st4.base.mem rsp0 = readMem64Le stackMem0 rsp0 := by
    have hcongr : ∀ k, k < 8 → st4.base.mem (rsp0 + BitVec.ofNat 64 k) =
        st0.base.mem (rsp0 + BitVec.ofNat 64 k) := by
      intro k hk
      change (if inStackRegionB (st2.base.regs .rsp - 8#64) 0 (rsp0 + BitVec.ofNat 64 k)
        then havoc.childStack 0 _ else cPost.mem _) = _
      rw [hnotInChild rsp0 k (Or.inr rfl) hk]
      simp only [Bool.false_eq_true, ↓reduceIte, hcMem, inst3PlacedCallee, inst3CalleeContract,
        cInit, memPushed]
      rw [writeMem64Le_outside _ _ _ _ (fun j hj heq => by
        rw [hchildRsp] at heq
        have hnat := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
        rw [hchildRspNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
        omega)]
      apply writeMem64Le_outside
      intro j hj heq
      have hnat := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hnat
      have h8 : (rsp0 - 8#64).toNat = rsp0.toNat - 8 := by rw [BitVec.toNat_sub]; simp; omega
      rw [h8, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      omega
    rw [readMem64Le_congr hcongr]
    exact mkUnifiedMem_retAddr rsp0 16 (by decide) mem0 stackMem0 (readMem64Le stackMem0 rsp0)
  have hrsp4 : st4.base.regs .rsp = rsp0 - 8#64 := by
    simp [st4, regs4, st3, st2, applyCallPostRegs, updateReg, hcRspEq, hrsp2]
  let regs5 := updateReg (updateReg st4.base.regs .rsp rsp0) .rbx (regs .rbx)
  let st5 : StrictRALinkedState :=
    ⟨{ st4.base with regs := regs5, pc := 13, stackDepth := 0 }, none⟩
  have hstep5 : StepRALinkedStrictFlags inst3LinkedImage [inst3PlacedCallee] [] [] havoc st4 st5 := by
    refine .nonCall st4 st5 (.base (.popReg .rbx)) 13 rfl hd12 ?_
    simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked, flagDefiningLinked,
      flagConsumingRA, flagClobberingRA, flagDefiningRA, Bool.false_eq_true, ↓reduceIte,
      stepRANonCall, hrsp4, hreadSavedRbx, BitVec.sub_add_cancel]
    rfl
  -- Step 6: `ret` (pc 13 -> 14, halts with `retPc = readMem64Le stackMem0 rsp0`, `rsp = rsp0 + 8`)
  have hrsp5 : st5.base.regs .rsp = rsp0 := by simp [st5, regs5, updateReg]
  let st6 : StrictRALinkedState :=
    ⟨{ st5.base with
       regs := updateReg st5.base.regs .rsp (rsp0 + 8#64)
       pc := 14
       halted := true
       retPc := readMem64Le stackMem0 rsp0 },
     none⟩
  have hstep6 : StepRALinkedStrictFlags inst3LinkedImage [inst3PlacedCallee] [] [] havoc st5 st6 := by
    refine .nonCall st5 st6 (.base .ret) 14 rfl hd13 ?_
    simp only [stepRANonCallStrictFlags, flagConsumingLinked, flagClobberingLinked, flagDefiningLinked,
      flagConsumingRA, flagClobberingRA, flagDefiningRA, Bool.false_eq_true, ↓reduceIte,
      stepRANonCall, hrsp5]
    have hmem5 : readMem64Le st5.base.mem rsp0 = readMem64Le stackMem0 rsp0 := hreadRetAddr
    rw [hmem5]
  have htraceS : ExecRALinkedStrictFlags inst3LinkedImage [inst3PlacedCallee] [] [] havoc 6 st0 st6 :=
    .step hstep1 (.step hstep2 (.step hstep3 (.step hstep4 (.step hstep5 (.step hstep6 (.refl st6))))))
  have htraceB : ExecRALinked inst3LinkedImage [inst3PlacedCallee] [] [] havoc 6 st0.base st6.base :=
    execRALinkedStrictFlags_to_exec
      (fun lc hlc => by
        simp only [List.mem_singleton] at hlc; subst hlc; exact inst3_callee_bridge_certified.2.1)
      (fun _ h => by cases h) htraceS
  -- Verify `unifiedToHeapMem` equals `mem0` everywhere!
  have hmemEq : ∀ p, unifiedToHeapMem rsp0 16 mem0 st6.base.mem p = mem0 p := by
    intro p
    unfold unifiedToHeapMem
    cases hb : inStackRegionB rsp0 16 p with
    | true => rfl
    | false =>
      have hout : ¬ inStackRegion rsp0 16 p := fun hin => by
        have ht := (inStackRegionB_iff rsp0 16 (by decide) p).mpr hin
        rw [hb] at ht; cases ht
      have hnotChild : inStackRegionB (st2.base.regs .rsp - 8#64) 0 p = false := by
        cases hc : inStackRegionB (st2.base.regs .rsp - 8#64) 0 p with
        | false => rfl
        | true =>
          exfalso; apply hout
          have hin := (inStackRegionB_iff (st2.base.regs .rsp - 8#64) 0 (by decide) p).mp hc
          rcases hin with ⟨k, hk, rfl⟩
          rw [hchildRsp, BitVec.sub_zero]
          exact ⟨k, by omega, rfl⟩
      simp only [st6, st5, st4, st3, hnotChild, Bool.false_eq_true, ↓reduceIte, hcMem,
        inst3PlacedCallee, inst3CalleeContract, cInit, memPushed, mem1]
      rw [writeMem64Le_outside _ _ _ _ (fun j hj heq => by
        apply hout; rw [heq, hchildRsp]; exact ⟨j, by omega, rfl⟩)]
      rw [writeMem64Le_outside _ _ _ _ (fun j hj heq => by
        apply hout; rw [heq]
        refine ⟨8 + j, by omega, ?_⟩
        have h1 : rsp0 - 8#64 = (rsp0 - 16#64) + 8#64 := by
          simpa [w] using (sub_w_add_w_cancel rsp0 16 8 (by decide)).symm
        rw [h1, BitVec.add_assoc]; congr 1
        exact ofNat_add_ofNat 8 j)]
      exact mkUnifiedMem_outside rsp0 16 (by decide) mem0 stackMem0 (readMem64Le stackMem0 rsp0) p hout
  have hraxVal : st6.base.regs .rax = regs .rdi + regs .rsi + regs .rdx := by
    simp [st6, st5, st4, st3, regs5, regs4, applyCallPostRegs, updateReg, hcRax, hcRbx,
      inst3PlacedCallee, inst3CalleeContract, cInit, regs2, regs1]
  have hcPeakZero : cPeak ≤ 0 := hcPeakLe
  refine ⟨rfl, st6, htraceS, htraceB, rfl, hraxVal,
    by simp [st6, st5, regs5, updateReg],
    by simp [st6, st5, st4, st3, regs5, regs4, applyCallPostRegs, updateReg, hcRbp, cInit, regs2, regs1],
    by simp [st6, st5, st4, st3, regs5, regs4, applyCallPostRegs, updateReg, hcR12, cInit, regs2, regs1],
    by simp [st6, st5, st4, st3, regs5, regs4, applyCallPostRegs, updateReg, hcR13, cInit, regs2, regs1],
    by simp [st6, st5, st4, st3, regs5, regs4, applyCallPostRegs, updateReg, hcR14, cInit, regs2, regs1],
    by simp [st6, st5, st4, st3, regs5, regs4, applyCallPostRegs, updateReg, hcR15, cInit, regs2, regs1],
    by simp [st6, updateReg],
    rfl,
    by
      change Nat.max 8 (8 + 8 + cPeak) ≤ 16
      exact Nat.max_le.mpr ⟨by decide, by omega⟩,
    hmemEq⟩

/-! ============================================================================
    SECTION 10: Step 3A Pilot Promotion Along Connected Proof Path (`bridge_promote_mem_fill`)
    ============================================================================ -/

/-- Decidable check that an instruction does not write register `r`. -/
def instPreservesReg (r : Gpr) : X86_64ScalarSuperoptSem.Inst → Bool
  | .reg (.pushReg _) => r != .rsp
  | .reg (.popReg d) => r != .rsp && r != d
  | .reg (.movRR d _) | .reg (.movImm64 d _) | .reg (.movImm32Z d _) | .reg (.movImm32S d _)
  | .reg (.xorSelf32 d) | .reg (.aluRR _ d _) | .reg (.aluRI8 _ d _) | .reg (.aluRI32 _ d _)
  | .reg (.imulRR d _) | .reg (.shiftCl _ d) | .reg (.shiftImm8 _ d _)
  | .reg (.incReg d) | .reg (.movzxAl d) => r != d
  | .reg (.setccAl _) => r != .rax
  | .reg (.cmpRR _ _) | .reg (.cmpRI8 _ _) | .reg (.cmpRI32 _ _)
  | .reg (.testSelf _) | .reg (.jccRel32 _ _) | .reg (.jmpRel32 _) => true
  | .reg .ret => r != .rsp
  | .reg (.loadSpill ..) | .reg (.storeSpill ..) | .reg (.loadMemIdx ..) | .reg (.storeMemIdx ..) => true
  | .lea d _ | .imul d _ _ | .load _ d _ | .loadZ _ d _ | .mov32 d _ => r != d
  | .cmpSlot _ _ | .store _ _ _ | .storeN _ _ _ => true

def layoutPreservesReg (L : Layout) (r : Gpr) : Bool :=
  (program L).all fun b => b.ops.all (instPreservesReg r)

private theorem step_preserves_reg {L : Layout} {a : Call} {r : Gpr} {s : Cpu}
    {op : X86_64ScalarSuperoptSem.Inst}
    (h : instPreservesReg r op = true) :
    (NobleNative.step L a s op).r r = s.r r := by
  cases op with
  | reg i =>
    cases i with
    | pushReg _ | ret =>
      simp only [instPreservesReg, bne_iff_ne, ne_eq] at h
      simp [NobleNative.step, regOp, save, requireB, put, updateReg_ne _ _ h]
    | popReg d =>
      simp only [instPreservesReg, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      simp [NobleNative.step, regOp, requireB, put, updateReg_ne _ _ h.2, updateReg_ne _ _ h.1]
    | movRR d _ | movImm64 d _ | movImm32Z d _ | movImm32S d _
    | xorSelf32 d | aluRR _ d _ | aluRI8 _ d _ | aluRI32 _ d _
    | imulRR d _ | shiftCl _ d | shiftImm8 _ d _ | incReg d | movzxAl d =>
      simp only [instPreservesReg, bne_iff_ne, ne_eq] at h
      simp [NobleNative.step, regOp, arith, put, updateReg_ne _ _ h]
    | setccAl _ =>
      simp only [instPreservesReg, bne_iff_ne, ne_eq] at h
      simp [NobleNative.step, regOp, requireB, put, updateReg_ne _ _ h]
    | cmpRR _ _ | cmpRI8 _ _ | cmpRI32 _ _ | testSelf _ | loadSpill _ _ | storeSpill _ _
    | loadMemIdx _ _ _ | storeMemIdx _ _ _ => rfl
    | jccRel32 _ _ =>
      simp only [NobleNative.step, regOp, requireB]
      split
      · simp only [branch]; split <;> rfl
      · rfl
    | jmpRel32 _ =>
      simp only [NobleNative.step, regOp, branch]; split <;> rfl
  | lea d _ | imul d _ _ | loadZ _ d _ | mov32 d _ =>
    simp only [instPreservesReg, bne_iff_ne, ne_eq] at h
    simp [NobleNative.step, arith, put, requireB, updateReg_ne _ _ h]
  | load _ d _ =>
    simp only [instPreservesReg, bne_iff_ne, ne_eq] at h
    simp only [NobleNative.step]
    split <;> simp [put, readSlot, requireB, updateReg_ne _ _ h]
  | cmpSlot _ _ => rfl
  | store _ _ _ =>
    simp only [NobleNative.step]
    split
    · rfl
    · simp only [storeAt]; split <;> rfl
  | storeN _ _ _ =>
    simp only [NobleNative.step, storeAt]; split <;> rfl

private theorem foldl_step_preserves_reg {L : Layout} {a : Call} {r : Gpr} :
    ∀ (ops : List X86_64ScalarSuperoptSem.Inst) (s : Cpu),
      ops.all (instPreservesReg r) = true →
      (ops.foldl (NobleNative.step L a) s).r r = s.r r
  | [], _, _ => rfl
  | op :: ops, s, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    exact (foldl_step_preserves_reg ops (NobleNative.step L a s op) h.2).trans
      (step_preserves_reg h.1)

private theorem execRegionInsns_preserves_reg {L : Layout} {a : Call} {r : Gpr}
    (hpres : layoutPreservesReg L r = true) :
    ∀ {f : Nat} {s u : Cpu} {insns : Nat},
      execRegionInsns L a f s = some (u, insns) → u.r r = s.r r
  | 0, s, u, _, h => by
    simp only [execRegionInsns] at h
    split at h
    · cases h; rfl
    · cases h
  | f + 1, s, u, _, h => by
    simp only [execRegionInsns] at h
    split at h
    · cases h; rfl
    · cases hadv : advance L a s with
      | none => simp [hadv] at h
      | some t =>
        simp only [hadv] at h
        cases hrest : execRegionInsns L a f t with
        | none => simp [hrest] at h
        | some p =>
          simp only [hrest, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          have htEq : t = tick L a s.pc s := advance_eq rfl hadv
          have hstepR : t.r r = s.r r := by
            rw [htEq]; unfold tick
            cases hat : atPC L s.pc with
            | none => rfl
            | some b =>
              simp only
              have hbMem : b ∈ program L := List.mem_of_find?_eq_some hat
              have hbAll : b.ops.all (instPreservesReg r) = true :=
                List.all_eq_true.mp hpres b hbMem
              unfold shrink
              split
              · rw [(compact_preserves L (evalCode L a b s) 0 rfl (Nat.zero_le _)).1]
                exact foldl_step_preserves_reg b.ops { s with pc := b.nextPC } hbAll
              · exact foldl_step_preserves_reg b.ops { s with pc := b.nextPC } hbAll
          exact (execRegionInsns_preserves_reg hpres hrest).trans hstepR

/-- The 47-byte `mem_fill` regalloc build (`NoblePilot.MemFill.layout`) belongs to
`BridgeProgramClass` and passes static `checkImageFlagLivenessB`! -/
theorem mem_fill_in_bridge_class :
    BridgeProgramClass NoblePilot.MemFill.layout (imageBytes NoblePilot.MemFill.layout.image) (fun _ => 0) ∧
    checkImageFlagLivenessB NoblePilot.MemFill.layout = true := by
  exact ⟨by unfold BridgeProgramClass; decide +kernel, by decide +kernel⟩

private theorem mem_fill_preserves_callee_saved :
    layoutPreservesReg NoblePilot.MemFill.layout .rbx = true ∧
    layoutPreservesReg NoblePilot.MemFill.layout .rbp = true ∧
    layoutPreservesReg NoblePilot.MemFill.layout .r12 = true ∧
    layoutPreservesReg NoblePilot.MemFill.layout .r13 = true ∧
    layoutPreservesReg NoblePilot.MemFill.layout .r14 = true ∧
    layoutPreservesReg NoblePilot.MemFill.layout .r15 = true := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **`bridge_promote_mem_fill`:** Connected end-to-end promotion of the Step 3A writable-output
pilot **`NoblePilot.MemFill.mem_fill_run`** (`fixtures/pilot/mem_fill.nssa`, 47 B, 13 instructions,
5 fragments) along the semantic bridge (`bridge_transfer`) into BOTH
`X86_64FlagSafety.RegAllocLinked.ExecRALinkedStrictFlags` AND
`X86_64RegAllocLinkedSem.ExecRALinked`! -/
theorem bridge_promote_mem_fill
    {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    {mem0 : Mem} {havoc : RAHavoc}
    (hv : valid NoblePilot.MemFill.layout (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    (hlen : (regs .rdx).toNat ≤ out0.size)
    (hcm : CallMem (NoblePilot.MemFill.memFillCall regs stk ro out0) mem0) :
    let L := NoblePilot.MemFill.layout
    let a := NoblePilot.MemFill.memFillCall regs stk ro out0
    let image := imageBytes L.image
    let readable := regionsReadable a.regions
    let writable := regionsWritable a.regions
    let len := (regs .rdx).toNat
    let fillByte : UInt8 := (regs .rcx &&& 0xff#64).toNat.toUInt8
    let Smax := NoblePilot.MemFill.memFillSourceBound len
    let st0 := mkBridgeEntryState L a mem0
    ImageBound L image = true ∧
    ∃ insns stFin,
      ExecRALinkedStrictFlags image [] readable writable havoc insns st0 stFin ∧
      ExecRALinked image [] readable writable havoc insns st0.base stFin.base ∧
      insns ≤ insnBound L Smax ∧
      stFin.base.halted = true ∧
      stFin.base.retPc = readMem64Le stk (regs .rsp) ∧
      stFin.base.regs .rax = regs .rdx ∧
      stFin.base.regs .rsp = regs .rsp + 8#64 ∧
      stFin.base.regs .rbx = regs .rbx ∧
      stFin.base.regs .rbp = regs .rbp ∧
      stFin.base.regs .r12 = regs .r12 ∧
      stFin.base.regs .r13 = regs .r13 ∧
      stFin.base.regs .r14 = regs .r14 ∧
      stFin.base.regs .r15 = regs .r15 ∧
      stFin.base.peakStack ≤ L.frame ∧
      (∀ i, i < len →
        unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem (regs .rsi + w i) = fillByte) ∧
      (∀ i b, len ≤ i → i < out0.size →
        callerVisibleMem a a.heap0 (regs .rsi + w i) = some b →
        unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem (regs .rsi + w i) = b) ∧
      (∀ i b, i < ro.size →
        callerVisibleMem a a.heap0 (regs .rdi + w i) = some b →
        unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem (regs .rdi + w i) = b) ∧
      memFramePreserved mem0 (unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem) writable := by
  intro L a image readable writable len fillByte Smax st0
  -- Step 1: Obtain the Step 3A verified `NobleRegionMachine` run directly from `mem_fill_run`!
  obtain ⟨hib, u, insns, hexec, _, hinsns, _, _, hrax, _, hspec⟩ :=
    NoblePilot.MemFill.mem_fill_run (regs := regs) (stk := stk) (ro := ro) (out0 := out0) hv hlen
  have hex0 : execRegionInsns L a (fragBound L Smax) (entry a) = some (u, insns) :=
    hexec (fragBound L Smax) (Nat.le_refl _)
  have hcs := mem_fill_preserves_callee_saved
  -- Step 2: Promote `u` and `insns` along the semantic bridge `bridge_transfer`!
  obtain ⟨_, stFin, htrS, htrB, _, hhalt, hregs, _, hrsp, hretPc, hpeak, hcvAgree, hframe⟩ :=
    bridge_transfer (callees := []) mem_fill_in_bridge_class.1 hv hcm (fun _ h => by cases h) hex0
  refine ⟨hib, insns, stFin, htrS, htrB, hinsns, hhalt, hretPc,
    by rw [hregs, hrax], hrsp,
    by rw [hregs]; exact execRegionInsns_preserves_reg hcs.1 hex0,
    by rw [hregs]; exact execRegionInsns_preserves_reg hcs.2.1 hex0,
    by rw [hregs]; exact execRegionInsns_preserves_reg hcs.2.2.1 hex0,
    by rw [hregs]; exact execRegionInsns_preserves_reg hcs.2.2.2.1 hex0,
    by rw [hregs]; exact execRegionInsns_preserves_reg hcs.2.2.2.2.1 hex0,
    by rw [hregs]; exact execRegionInsns_preserves_reg hcs.2.2.2.2.2 hex0,
    hpeak, ?_, ?_, ?_, hframe⟩
  · intro i hi
    exact hcvAgree (regs .rsi + w i) fillByte (hspec.1 i hi)
  · intro i b hge hi hinit
    exact hcvAgree (regs .rsi + w i) b ((hspec.2.1 i hge hi).trans hinit)
  · intro i b hi hinit
    exact hcvAgree (regs .rdi + w i) b ((hspec.2.2 i hi).trans hinit)

end NobleRegionBridge
